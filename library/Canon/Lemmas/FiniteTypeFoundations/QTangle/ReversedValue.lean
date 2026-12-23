import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.OneStrand
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Singles
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Reversed

/-!
# The value of a diagram with components run backwards

Running components backwards turns their strands in the value, with a sign for each end of a
chord on them; the series `ν` does not see this.

## Main results

* `FiniteTypeFoundations.turn_nu`: the series `ν` is its own turned image.
* `FiniteTypeFoundations.QTangleDecomposition.IsReversalOf.completedChordsToJacobi_withNu`: the value.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Kontsevich
open Jacobi (IsCutting IsJoining SiteKind skeletonKinds)
open StrandChord.CompletedChordAlgebra (pull glue)

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **The series `ν` is its own turned image.** -/
theorem turn_nu (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) :
    glue ℚ (fun a : Fin 1 => (a, 0)) (fun _ => true) (nu Φ) = nu Φ := by
  have h1 := Relations.nu_mul_zigzag_eq_one hΦ hG
  have hc : Commute (nu Φ) (StrandChord.zigzag ℚ Φ) := by
    have h := QTangleDecomposition.commute_completed_pull_single (0 : Fin 1) (nu Φ)
      (StrandChord.zigzag ℚ Φ)
    rwa [show singleStrand (0 : Fin 1) = some from funext fun a => by
      rw [singleStrand, if_pos (Subsingleton.elim a 0), Subsingleton.elim (0 : Fin 1) a],
      CompletedChordAlgebra.pull_some] at h
  have h2 := congrArg (glue ℚ (fun a : Fin 1 => (a, 0)) fun _ => true) h1
  rw [CompletedChordAlgebra.glue_turnAll_mul, turn_zigzag hΦ hG,
    CompletedChordAlgebra.glue_turnAll_one] at h2
  calc glue ℚ (fun a : Fin 1 => (a, 0)) (fun _ => true) (nu Φ)
      = nu Φ * StrandChord.zigzag ℚ Φ * glue ℚ (fun a : Fin 1 => (a, 0)) (fun _ => true) (nu Φ) :=
        by rw [h1, one_mul]
    _ = nu Φ := by rw [mul_assoc, h2, mul_one]

namespace QTangleDecomposition

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A series on one component goes through the turning of components, turned with it. -/
theorem glue_turn_pull_single_mul (r : X → Bool) (x : X) (b : CompletedChordAlgebra ℚ (Fin 1))
    (y : CompletedChordAlgebra ℚ X) :
    glue ℚ (fun z : X => (z, 0)) r (pull ℚ (singleStrand x) b * y) =
      pull ℚ (singleStrand x) (glue ℚ (fun a : Fin 1 => (a, 0)) (fun _ => r x) b) *
        glue ℚ (fun z : X => (z, 0)) r y := by
  have hp : Function.Injective fun z : X => (z, 0) := fun a b h => (Prod.mk.inj h).1
  have hsup : CompletedChordAlgebra.SupportedOn ℚ {x} (pull ℚ (singleStrand x) b) :=
    (CompletedChordAlgebra.supportedOn_pull _ b).mono fun a ha => by
      by_contra hne
      exact ha (if_neg hne)
  have hturn : glue ℚ (fun z : X => (z, 0)) r (pull ℚ (singleStrand x) b) =
      pull ℚ (singleStrand x) (glue ℚ (fun a : Fin 1 => (a, 0)) (fun _ => r x) b) := by
    refine (CompletedChordAlgebra.pull_glue ℚ (fun a b h => (Prod.mk.inj h).1) hp
      (fun a s h => ⟨?_, rfl, ?_⟩) (fun s k h => ⟨k, ?_, rfl⟩) b).symm
    · rwa [Subsingleton.elim s 0] at h ⊢
    · by_cases e : a = x
      · rw [e]
      · simp [singleStrand, if_neg e] at h
    · rwa [Subsingleton.elim s 0] at h ⊢
  rw [← hturn]
  cases hx : r x
  · exact CompletedChordAlgebra.glue_mul_of_last hp (S := {x})
      (fun a ha => ⟨by rw [Set.mem_singleton_iff.1 ha, hx],
        fun c hc e => absurd e hc⟩) hsup y
  · rw [(commute_completed_pull_single x b y).eq]
    exact CompletedChordAlgebra.glue_mul_of_last_turned hp (S := {x})
      (fun a ha => ⟨by rw [Set.mem_singleton_iff.1 ha, hx],
        fun c hc e => absurd e hc⟩) y hsup

/-- Powers of `ν` go through the turning of components. -/
theorem glue_turn_withNu (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (D : QTangleDecomposition X)
    (r : X → Bool) (n : X → ℕ) :
    glue ℚ (fun z : X => (z, 0)) r (D.withNu Φ n) =
      (Finset.univ.toList.map fun x => pull ℚ (singleStrand x) (nu Φ ^ n x)).prod *
        glue ℚ (fun z : X => (z, 0)) r (D.compositeValue Φ) := by
  rw [withNu]
  induction Finset.univ.toList (α := X) with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [show onComponent x (nu Φ ^ n x) = pull ℚ (singleStrand x) (nu Φ ^ n x) from rfl,
      glue_turn_pull_single_mul, ih]
    cases r x
    · rw [CompletedChordAlgebra.glue_self]
    · rw [CompletedChordAlgebra.glue_turnAll_pow, turn_nu hΦ hG]

namespace IsReversalOf

variable {D D' : QTangleDecomposition X} {r : X → Bool} (h : D'.IsReversalOf D r)
include h

omit [Fintype X] [DecidableEq X] in
theorem mem_walk_iff (x : X) (s : ℕ × ℕ) : s ∈ D'.walk x ↔ s ∈ D.walk x := by
  cases hx : r x
  · rw [h.walk_same x hx]
  · rw [(h.walk_back x hx).mem_iff, List.mem_reverse]

omit [Fintype X] [DecidableEq X] in
theorem mem_points_iff (s : ℕ × ℕ) :
    s ∈ QTangle.points D'.top D'.levels ↔ s ∈ QTangle.points D.top D.levels := by
  constructor <;> intro hs
  · obtain ⟨x, hx, -⟩ := D'.covers s hs
    exact (D.walk_nodup x).2 s ((h.mem_walk_iff x s).1 hx)
  · obtain ⟨x, hx, -⟩ := D.covers s hs
    exact (D'.walk_nodup x).2 s ((h.mem_walk_iff x s).2 hx)

omit [Fintype X] [DecidableEq X] in
theorem length_levels : D'.levels.length = D.levels.length := by
  simpa using congrArg List.length h.shapes

omit [Fintype X] [DecidableEq X] in
theorem numMinima_eq : D'.numMinima = D.numMinima := by
  funext x
  have e : List.finRange D'.levels.length =
      (List.finRange D.levels.length).map (Fin.cast h.length_levels.symm) :=
    List.ext_getElem (by simp [h.length_levels]) fun i hi hi' => by simp
  rw [numMinima, numMinima, e, List.countP_map]
  refine List.countP_congr fun j _ => ?_
  have hs : D'.levels[(Fin.cast h.length_levels.symm j : Fin _)].shape = D.levels[j].shape := by
    have := List.getElem_of_eq h.shapes (i := j.1) (by simp [h.length_levels])
    simpa using this
  simp only [Function.comp_apply, Fin.getElem_fin, Fin.val_cast] at hs ⊢
  rw [hs]
  split <;> simp_all [h.mem_walk_iff]

omit [Fintype X] in
/-- **The composite value of a diagram with components run backwards.** -/
theorem completedChordsToJacobi_compositeValue :
    completedChordsToJacobi ℚ D.closed (D'.compositeValue Φ) =
      completedChordsToJacobi ℚ D.closed
        (glue ℚ (fun z : X => (z, 0)) r (D.compositeValue Φ)) := by
  classical
  let ε : D.Strand ≃ D'.Strand :=
    Equiv.subtypeEquivRight fun s => (h.mem_points_iff s).symm
  have hε : ∀ s, (ε s).1 = s.1 := fun _ => rfl
  -- the product of the values of the levels, on the strands of `D'`
  have hprod : (List.ofFn (D'.levelValue Φ)).prod =
      glue ℚ (fun s : D.Strand => (ε s, 0)) (fun _ => false)
        (List.ofFn (D.levelValue Φ)).prod := by
    have hf : ∀ (k : D'.Strand) (i : D.Strand), some (ε.symm k) = some i ↔ ε i = k := fun k i => by
      rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]
    have hmove : ∀ y : CompletedChordAlgebra ℚ D.Strand,
        glue ℚ (fun s => (ε s, 0)) (fun _ => false) y =
          pull ℚ (fun k => some (ε.symm k)) y := fun y => by
      conv_rhs => rw [← CompletedChordAlgebra.glue_self ℚ (fun _ => 0) y]
      rw [CompletedChordAlgebra.pull_glue_of_injective hf (fun a b hab => (Prod.mk.inj hab).1)]
    rw [hmove, map_list_prod]
    refine congrArg List.prod (List.ext_getElem (by simp [h.length_levels]) fun j hj hj' => ?_)
    simp only [List.getElem_ofFn, List.getElem_map, levelValue, CompletedChordAlgebra.pull_pull]
    have hjD : j < D.levels.length := by simpa using hj'
    have hjD' : j < D'.levels.length := by simpa using hj
    have hs : D'.levels[j].shape = D.levels[j].shape := by
      have e := List.getElem_of_eq h.shapes (i := j) (by rw [List.length_map]; exact hjD')
      rw [List.getElem_map, List.getElem_map] at e
      exact e
    have key : ∀ {sh sh' : Level.Shape}, sh = sh' →
        pull ℚ (fun s : D'.Strand =>
          if hh : s.1.1 = j ∧ s.1.2 < sh.width then some (⟨s.1.2, hh.2⟩ : Fin sh.width) else none)
          (Level.Shape.value Φ sh) =
        pull ℚ (fun s : D'.Strand =>
          if hh : s.1.1 = j ∧ s.1.2 < sh'.width then some (⟨s.1.2, hh.2⟩ : Fin sh'.width) else none)
          (Level.Shape.value Φ sh') := by
      rintro sh _ rfl
      rfl
    refine (key hs).trans ?_
    refine congrArg (fun f => pull ℚ f _) (funext fun s => ?_)
    simp only [Option.bind_some]
    rfl
  have hpε : Function.Injective fun s : D.Strand => (ε s, 0) := fun a b hab =>
    ε.injective (Prod.mk.inj hab).1
  have hcomp : ∀ s : D.Strand, D'.componentOf (ε s) = D.componentOf s := fun s =>
    (D'.componentOf_eq_iff _ _).2
      ((h.mem_walk_iff _ _).2 ((D.componentOf_eq_iff s _).1 rfl))
  let t : D.Strand → Bool := fun s => !D'.isUp s.1
  let p : D.Strand → X × ℕ := fun s =>
    (D.componentOf s, (D'.walk (D.componentOf s)).idxOf s.1)
  let q : D.Strand → X × ℕ := fun s =>
    if r (D.componentOf s) then
      (D.componentOf s, (D.walk (D.componentOf s)).length - 1 -
        (D.walk (D.componentOf s)).idxOf s.1)
    else D.piece s
  have hpiece : ∀ s, D'.piece (ε s) = p s := fun s => by
    rw [piece, hcomp s, hε s]
  have hp : Function.Injective p := fun a b hab => by
    rw [← hpiece, ← hpiece] at hab
    exact ε.injective (piece_injective D' hab)
  have hidx : ∀ s : D.Strand, (D.walk (D.componentOf s)).idxOf s.1 <
      (D.walk (D.componentOf s)).length := fun s =>
    List.idxOf_lt_length_iff.2 ((D.componentOf_eq_iff s _).1 rfl)
  have hq : Function.Injective q := fun a b hab => by
    have hc : D.componentOf a = D.componentOf b := by
      have := congrArg Prod.fst hab
      simp only [q] at this
      split_ifs at this <;> exact this
    refine piece_injective D ?_
    simp only [q, hc] at hab
    split_ifs at hab with hb
    · simp only [piece, hc, Prod.mk.injEq, true_and] at hab ⊢
      have ha := hidx a
      rw [hc] at ha
      have hb' := hidx b
      omega
    · exact hab
  -- the two values, with the turned levels joined
  have e₁ : D'.compositeValue Φ = glue ℚ p t (List.ofFn (D.levelValue Φ)).prod := by
    rw [compositeValue, hprod]
    refine CompletedChordAlgebra.glue_glue ℚ hpε (piece_injective D') _ _ hp
      (fun s => by rw [hpiece]) (fun a b _ hlt => Or.inl ?_) (fun s => ?_) _
    · rwa [hpiece, hpiece]
    · simp [t, hε]
  have e₂ : glue ℚ (fun z : X => (z, 0)) r (D.compositeValue Φ) =
      glue ℚ q t (List.ofFn (D.levelValue Φ)).prod := by
    rw [compositeValue]
    refine CompletedChordAlgebra.glue_glue ℚ (piece_injective D)
      (fun a b hab => (Prod.mk.inj hab).1) _ _ hq (fun s => ?_) (fun a b hab hlt => ?_)
      (fun s => ?_) _
    · simp only [q]
      split_ifs <;> rfl
    · have hc : D.componentOf a = D.componentOf b := by
        simp only [q] at hab
        split_ifs at hab <;> exact hab
      refine Or.inr ⟨hc, ?_⟩
      change if r (D.componentOf a) = true then _ else _
      simp only [q, hc] at hlt ⊢
      split_ifs at hlt ⊢ with hb
      · simp only [piece, hc]
        have ha := hidx a
        rw [hc] at ha
        simp only at hlt
        omega
      · exact hlt
    · simp only [t, piece]
      rw [show D'.isUp s.1 = (D.isUp s.1 ^^ r (D.componentOf s)) from
        h.isUp _ _ ((D.componentOf_eq_iff s _).1 rfl)]
      cases D.isUp s.1 <;> cases r (D.componentOf s) <;> rfl
  rw [e₁, e₂]
  -- the strands of a component in the order of `D'`
  let l : X → List D.Strand := fun x =>
    (D'.walk x).attach.map fun s => ⟨s.1, (h.mem_points_iff _).1 ((D'.walk_nodup x).2 _ s.2)⟩
  have hval : ∀ x, (l x).map Subtype.val = D'.walk x := fun x => by
    simp [l, List.map_map, Function.comp_def, List.attach_map_subtype_val]
  have hcx : ∀ x, ∀ s ∈ l x, D.componentOf s = x := fun x s hs => by
    refine (D.componentOf_eq_iff s x).2 ((h.mem_walk_iff x s.1).1 ?_)
    rw [← hval x]
    exact List.mem_map_of_mem hs
  have hcut : IsCutting l := by
    refine ⟨fun x => List.Nodup.of_map Subtype.val (hval x ▸ (D'.walk_nodup x).1),
      fun x y hxy a ha hb => hxy ((hcx x a ha).symm.trans (hcx y a hb)), fun s => ?_⟩
    have hs : s.1 ∈ (l (D.componentOf s)).map Subtype.val :=
      hval _ ▸ (h.mem_walk_iff _ _).2 ((D.componentOf_eq_iff s _).1 rfl)
    obtain ⟨s', hs', e⟩ := List.mem_map.mp hs
    exact ⟨D.componentOf s, Subtype.ext e ▸ hs'⟩
  have hord : ∀ x, List.Pairwise (fun a b => (p a).2 < (p b).2) (l x) := fun x => by
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    have e : ∀ k (hk : k < (l x).length), (p (l x)[k]).2 = k := fun k hk => by
      have hk' : k < (D'.walk x).length := by simpa [← hval x] using hk
      simp only [p, hcx x _ (List.getElem_mem hk)]
      rw [show (l x)[k].1 = (D'.walk x)[k] by simp [l], (D'.walk_nodup x).1.idxOf_getElem k hk']
    rw [e i hi, e j hj]
    exact hij
  refine Subtype.ext (funext fun d => D.completedChordsToJacobi_glue_congr hp hq l
    ⟨hcut, fun y => Or.inr ⟨fun _ _ => rfl, skeletonKinds_interval_or_circle D.closed y⟩⟩
    (fun x s hs => hcx x s hs) (fun x s hs => ?_)
    (fun x => ⟨l x, SiteKind.SameLegs.of_eq _ rfl, hord x⟩) (fun x => ?_) t _ d)
  · simp only [q, hcx x s hs, piece]
    split_ifs <;> rfl
  · cases hx : r x
    · refine ⟨l x, SiteKind.SameLegs.of_eq _ rfl, (hord x).imp_of_mem fun {a b} ha hb hab => ?_⟩
      simpa only [p, q, hcx x a ha, hcx x b hb, hx, piece, Bool.false_eq_true, if_false,
        h.walk_same x hx] using hab
    · have hcl : D.closed x = true := h.circles x hx
      let l' : List D.Strand := (D.walk x).reverse.attach.map fun s =>
        ⟨s.1, (D.walk_nodup x).2 _ (List.mem_reverse.1 s.2)⟩
      have hval' : l'.map Subtype.val = (D.walk x).reverse := by
        simp [l', List.map_map, Function.comp_def, List.attach_map_subtype_val]
      refine ⟨l', ?_, ?_⟩
      · simp only [skeletonKinds, hcl, SiteKind.SameLegs]
        obtain ⟨m, hm⟩ : (l x).map Subtype.val ~r l'.map Subtype.val := by
          rw [hval x, hval']; exact h.walk_back x hx
        refine ⟨m, List.map_injective_iff.2 Subtype.val_injective ?_⟩
        rwa [List.map_rotate]
      · refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
        have hlen : l'.length = (D.walk x).length := by simp [l']
        have e : ∀ k (hk : k < l'.length), D.componentOf l'[k] = x ∧
            (D.walk x).idxOf l'[k].1 = (D.walk x).length - 1 - k := fun k hk => by
          have hk' : k < (D.walk x).length := hlen ▸ hk
          have hg : l'[k].1 = (D.walk x)[(D.walk x).length - 1 - k] := by
            simp [l', List.getElem_reverse]
          refine ⟨(D.componentOf_eq_iff _ x).2 (hg ▸ List.getElem_mem _), ?_⟩
          rw [hg, (D.walk_nodup x).1.idxOf_getElem]
        obtain ⟨ci, ei⟩ := e i hi
        obtain ⟨cj, ej⟩ := e j hj
        simp only [q, ci, cj, hx, if_true, ei, ej]
        omega

/-- **The value with powers of `ν` of a diagram with components run backwards.** -/
theorem completedChordsToJacobi_withNu (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (n : X → ℕ) :
    completedChordsToJacobi ℚ D.closed (D'.withNu Φ fun x => D'.numMinima x + n x) =
      completedChordsToJacobi ℚ D.closed
        (glue ℚ (fun z : X => (z, 0)) r (D.withNu Φ fun x => D.numMinima x + n x)) := by
  rw [glue_turn_withNu hΦ hG, h.numMinima_eq]
  exact completedChordsToJacobi_singles_congr _ id _ h.completedChordsToJacobi_compositeValue

end IsReversalOf

end QTangleDecomposition

end FiniteTypeFoundations
