/-
A cut of a group with a free subgroup of finite index.
-/
import Canon.Bridge.Proofs.TorusTheorem.Fibre.NestedTree
import Canon.Bridge.Proofs.TorusTheorem.Fibre.GroupCut
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Index

/-!
# A splitting of a virtually free group over finite groups

The words of a free group that begin with a given letter form a set with finitely many jumps
under each right translation.  Spread over the cosets of a free subgroup of finite index it gives
such a set in the whole group, an optimal one is nested with its translates, and its tree is an
action with finite edge stabilisers and without fixed vertex.

Route: Stallings' theorem in the case of a virtually free group, by the optimal cuts of Dunwoody
and Krön.

## Main results

* `TorusTheorem.exists_tree_of_isFreeGroup`: the tree.
-/

open Set Canon Canon.OptimalCut
open scoped Pointwise

universe u

noncomputable section

namespace TorusTheorem

/-- In a free group the words that begin with a given letter have finitely many jumps. -/
theorem exists_cut_freeGroup (α : Type*) [Nonempty α] :
    ∃ S : Set (FreeGroup α), S.Infinite ∧ Sᶜ.Infinite ∧ jumpGroup S = ⊤ := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  let S : Set (FreeGroup α) := {w | w.toWord.head? = some (a, true)}
  have hpow : ∀ (b : Bool) (n : ℕ), (FreeGroup.mk [(a, b)] ^ n).toWord = List.replicate n (a, b) :=
    fun b n => by
      have hred : FreeGroup.IsReduced (List.replicate n (a, b)) := by
        induction n with
        | zero => exact .nil
        | succ n ih =>
          cases n with
          | zero => exact .singleton
          | succ n =>
            rw [List.replicate_succ, List.replicate_succ, FreeGroup.isReduced_cons_cons]
            exact ⟨fun _ => rfl, by rwa [← List.replicate_succ]⟩
      have h : ∀ n, FreeGroup.mk [(a, b)] ^ n = FreeGroup.mk (List.replicate n (a, b)) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', ih, FreeGroup.mul_mk]; rfl
      rw [h, FreeGroup.toWord_mk, hred.reduce_eq]
  have hinj : ∀ b, Function.Injective fun n : ℕ => FreeGroup.mk [(a, b)] ^ (n + 1) := fun b m n h => by
    have := congrArg (fun w : FreeGroup α => w.toWord.length) h
    simpa [hpow] using this
  refine ⟨S, ?_, ?_, ?_⟩
  · refine (infinite_range_of_injective (hinj true)).mono ?_
    rintro _ ⟨n, rfl⟩
    show (FreeGroup.mk [(a, true)] ^ (n + 1)).toWord.head? = _
    rw [hpow, List.replicate_succ, List.head?_cons]
  · refine (infinite_range_of_injective (hinj false)).mono ?_
    rintro _ ⟨n, rfl⟩
    show ¬ (FreeGroup.mk [(a, false)] ^ (n + 1)).toWord.head? = _
    rw [hpow, List.replicate_succ, List.head?_cons]
    simp
  · refine top_le_iff.1 (FreeGroup.closure_range_of α ▸ (Subgroup.closure_le _).2 ?_)
    rintro _ ⟨b, rfl⟩
    refine Set.Finite.subset (Set.toFinite ({1, (FreeGroup.of b)⁻¹} : Set _)) fun w hw => ?_
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    refine hw ?_
    show w.toWord.head? = _ ↔ (w * FreeGroup.of b).toWord.head? = _
    have hsub := FreeGroup.toWord_mul w (FreeGroup.of b)
    rw [FreeGroup.toWord_of] at hsub
    rcases List.eq_nil_or_concat' w.toWord with h0 | ⟨L, ⟨c, d⟩, hL⟩
    · exact absurd (FreeGroup.toWord_eq_nil_iff.1 h0) hne.1
    have hred : FreeGroup.IsReduced (L ++ [(c, d)]) := hL ▸ FreeGroup.isReduced_toWord
    by_cases hcancel : c = b ∧ d = false
    · obtain ⟨rfl, rfl⟩ := hcancel
      have hLne : L ≠ [] := fun e => hne.2 (by
        rw [e] at hL
        rw [← FreeGroup.mk_toWord (x := w), hL]
        rfl)
      have hw' : w * FreeGroup.of c = FreeGroup.mk L := by
        rw [← FreeGroup.mk_toWord (x := w), hL, ← FreeGroup.mul_mk, mul_assoc]
        have : FreeGroup.mk [(c, false)] * FreeGroup.of c = (1 : FreeGroup α) :=
          show (FreeGroup.of c)⁻¹ * FreeGroup.of c = 1 from inv_mul_cancel _
        rw [this, mul_one]
      rw [hw', FreeGroup.toWord_mk, (hred.infix (List.prefix_append L [(c, false)] |>.isInfix)).reduce_eq,
        hL, List.head?_append_of_ne_nil _ hLne]
    · have hext : FreeGroup.IsReduced ((L ++ [(c, d)]) ++ [(b, true)]) := by
        refine FreeGroup.IsReduced.append_overlap hred ?_ (by simp)
        rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
        exact ⟨fun e => by simpa using fun hd => hcancel ⟨e, hd⟩, .singleton⟩
      rw [hsub, hL, hext.reduce_eq, List.head?_append_of_ne_nil (L ++ [(c, d)]) (by simp)]

/-- A set of a free subgroup of finite index spreads over its cosets. -/
theorem exists_cut_of_finiteIndex {Q F : Type*} [Group Q] [Group F] (j : F →* Q)
    (hj : Function.Injective j) [j.range.FiniteIndex] {S : Set F} (hS : S.Infinite)
    (hS' : Sᶜ.Infinite) (hjump : jumpGroup S = ⊤) :
    ∃ C : Set Q, C.Infinite ∧ Cᶜ.Infinite ∧ jumpGroup C = ⊤ := by
  classical
  have : Finite (Q ⧸ j.range) := Subgroup.finiteIndex_iff_finite_quotient.1 inferInstance
  -- each element is one of finitely many representatives times an element of the subgroup
  let r : Q → Q := fun q => (QuotientGroup.mk (s := j.range) q⁻¹).out⁻¹
  have hr : ∀ q, q * (r q)⁻¹ ∈ j.range := fun q => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul j.range q⁻¹
    simp only [r, inv_inv, hk]
    simp [← mul_assoc]
  choose n hn using hr
  have hfin : (range r).Finite :=
    (finite_range fun c : Q ⧸ j.range => c.out⁻¹).subset fun _ ⟨q, hq⟩ => ⟨_, hq⟩
  have hrj : ∀ f q, r (j f * q) = r q := fun f q => by
    refine congrArg (fun c : Q ⧸ j.range => c.out⁻¹) (QuotientGroup.eq.2 ?_)
    simp
  have hnj : ∀ f q, n (j f * q) = f * n q := fun f q =>
    hj (by rw [map_mul, hn, hn, hrj, mul_assoc])
  have hout : ∀ f : F, n (j f) = f * n 1 := fun f => by simpa using hnj f 1
  have hSi : ∀ {A : Set F}, A.Infinite → (n ⁻¹' A).Infinite := fun {A} hA => by
    refine ((hA.image (f := fun f => j (f * (n 1)⁻¹)) fun f _ g _ e => ?_)).mono ?_
    · exact mul_right_cancel (hj e)
    · rintro _ ⟨f, hf, rfl⟩
      show n _ ∈ A
      rwa [hout, inv_mul_cancel_right]
  refine ⟨n ⁻¹' S, hSi hS, hSi hS', top_le_iff.1 fun s _ => ?_⟩
  refine (hfin.biUnion fun t _ => ?_ :
    (⋃ t ∈ range r, {q | r q = t ∧ ¬(n q ∈ S ↔ n (q * s) ∈ S)}).Finite).subset
    fun q hq => mem_biUnion ⟨q, rfl⟩ ⟨rfl, hq⟩
  have hj' : n (t * s) ∈ jumpGroup S := by rw [hjump]; exact Subgroup.mem_top _
  refine Set.Finite.of_finite_image (f := n) (hj'.subset ?_) fun q hq q' hq' e => ?_
  · rintro _ ⟨q, ⟨hqt, hq⟩, rfl⟩
    have : n (q * s) = n q * n (t * s) := by
      rw [← hnj, hn, ← hqt]
      simp [mul_assoc]
    show ¬(n q ∈ S ↔ n q * n (t * s) ∈ S)
    rwa [← this]
  · have h := hn q
    rw [e, hn, hq.1, hq'.1] at h
    exact mul_right_cancel h.symm

/-- **A virtually free group splits over finite groups.** A finitely generated group with a
non-trivial free subgroup of finite index acts on a tree without inversion and without fixed
vertex so that stabilisers of edges are finite. -/
theorem exists_tree_of_isFreeGroup {Q : Type u} [Group Q] [Group.FG Q] {F : Type*} [Group F]
    [IsFreeGroup F] [Nontrivial F] (j : F →* Q) (hj : Function.Injective j)
    [j.range.FiniteIndex] :
    ∃ (V : Type u) (_ : MulAction Q V) (T : SimpleGraph V), T.IsTree ∧
      TreeSplitting.PreservesAdj Q T ∧ TreeSplitting.NoInversion Q T ∧
      (∀ v : V, ∃ g : Q, g • v ≠ v) ∧
      ∀ u v : V, T.Adj u v → {g : Q | g • u = u ∧ g • v = v}.Finite := by
  classical
  let e := IsFreeGroup.toFreeGroup F
  have : Nonempty (IsFreeGroup.Generators F) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_subsingleton F e.toEquiv.subsingleton
  obtain ⟨S, hS, hS', hSj⟩ := exists_cut_freeGroup (IsFreeGroup.Generators F)
  have : (j.comp e.symm.toMonoidHom).range.FiniteIndex := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.symm.surjective, ← MonoidHom.range_eq_map]
    infer_instance
  obtain ⟨C₀, hC₀, hC₀', hC₀j⟩ := exists_cut_of_finiteIndex (j.comp e.symm.toMonoidHom)
    (hj.comp e.symm.injective) hS hS' hSj
  obtain ⟨C, hC, hC', hCj, hnest⟩ := exists_isNested_of_jumpGroup hC₀ hC₀' hC₀j
  exact exists_tree_of_isNested C hC hC' hnest fun s =>
    show s ∈ jumpGroup C from hCj ▸ Subgroup.mem_top s

end TorusTheorem
