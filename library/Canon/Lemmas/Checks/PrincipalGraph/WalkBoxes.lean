import Canon.Lemmas.PlanarAlgebra.Embedding.Completeness
import Canon.Lemmas.PlanarAlgebra.Embedding.VertexFacts

/-!
# Boxes of walks

The edges of the principal graph of a subfactor planar algebra stand for boxes with orthonormality
relations. A walk gets the composite of the boxes of its edges. Here the vertices may be infinitely
many; only the finite number of edges at each vertex is used.

* `sum_darts`, `sum_darts_lam`: the edges at one vertex resolve its projection with one string
  added, so the weights are an eigenvector;
* `adj_walkBox_walkBox`: boxes of walks of one length from one vertex are orthonormal;
* `sum_walkBox`: every box which begins at this vertex is expanded in them;
* `walkUnit_act`, `adj_walkUnit`, `mem_span_walkUnit`: pairs of walks with a common end multiply
  like matrix units, are exchanged by the adjoint, and span.
-/

noncomputable section

namespace Checks.PrincipalGraph

open PlanarEmbedding PlanarEmbedding.SubfactorCalculus Module Finset

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {Vtx : ℕ → Type*} (S : VertexSystem K Vtx)

/-- Only finitely many darts leave a vertex. -/
theorem finite_setOf_src_eq (v : Σ n, Vtx n) : {e : S.Dart | S.src e = v}.Finite := by
  have hf := S.finite_level
  let f : ∀ n, (Σ a : Vtx n, Σ b : Vtx (n + 1), Fin (S.count a b)) → S.Up := fun n x =>
    ⟨⟨n, x.1⟩, x.2.1, x.2.2⟩
  refine ((Set.finite_range fun x => Sum.inl (f v.1 x)).union
    (Set.finite_range fun x => Sum.inr (f (v.1 - 1) x))).subset ?_
  rintro (⟨⟨n, a⟩, b, i⟩ | ⟨⟨n, a⟩, b, i⟩) h
  · obtain rfl : (⟨n, a⟩ : Σ n, Vtx n) = v := h
    exact Or.inl ⟨⟨a, b, i⟩, rfl⟩
  · obtain rfl : (⟨n + 1, b⟩ : Σ n, Vtx n) = v := h
    exact Or.inr ⟨⟨a, b, i⟩, rfl⟩

/-- The darts that leave a vertex. -/
def darts (v : Σ n, Vtx n) : Finset S.Dart :=
  (finite_setOf_src_eq S v).toFinset

/-- The darts at the vertex `v` are those that start there. -/
theorem mem_darts {v : Σ n, Vtx n} {e : S.Dart} : e ∈ darts S v ↔ S.src e = v :=
  (finite_setOf_src_eq S v).mem_toFinset

/-- The boxes of the darts at a vertex give a resolution of its projection with one string added,
also when the whole graph is infinite. -/
theorem sum_darts (v : Σ n, Vtx n) :
    ∑ e ∈ darts S v, K.act (v.1 + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)) =
      K.cup v.1 (S.proj v) := by
  classical
  obtain ⟨k, a⟩ := v
  show ∑ e ∈ darts S ⟨k, a⟩, K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)) =
    K.cup k (EndBox.val (S.rep k a))
  have hTr : ∀ e ∈ darts S ⟨k, a⟩,
      K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)) ∈
          K.gr false (k + 1 + (k + 1)) ∧
        K.act (k + 1) (k + 1) (K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)))
            (K.cup k (EndBox.val (S.rep k a))) =
          K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)) := by
    intro e he
    have hs : S.src e = ⟨k, a⟩ := (mem_darts S).1 he
    have hem : S.edge e ∈ K.gr false (k + 1 + (S.tgt e).1) := by
      have h := S.edge_mem e
      rwa [hs] at h
    have ham : K.adj (S.edge e) ∈ K.gr false ((S.tgt e).1 + (k + 1)) := by
      have h := S.adj_edge_mem e
      rwa [hs] at h
    have hcup : K.act (S.tgt e).1 (k + 1) (K.adj (S.edge e))
        (K.cup k (EndBox.val (S.rep k a))) = K.adj (S.edge e) := by
      have h := S.adj_edge_cup_proj e
      rw [hs] at h
      exact h
    refine ⟨K.act_mem hem ham, ?_⟩
    rw [K.act_assoc hem ham (r := k + 1)
      (show K.cup k (EndBox.val (S.rep k a)) ∈ K.gr false (k + 1 + (k + 1)) from
        EndBox.val_mem (EndBox.addStrand (S.rep k a)))]
    exact congrArg _ hcup
  set Sm : K.EndBox (k + 1) := EndBox.of
    (∑ e ∈ darts S ⟨k, a⟩, K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)))
    (Submodule.sum_mem _ fun e he => (hTr e he).1) with hSm
  set P : K.EndBox (k + 1) := EndBox.addStrand (S.rep k a) with hPdef
  set R : K.EndBox (k + 1) := P - Sm with hRdef
  have hP : IsStarProjection P := EndBox.isStarProjection_addStrand (S.minimal k a).1
  suffices hR0 : R = 0 by
    exact (congrArg EndBox.val (sub_eq_zero.mp hR0)).symm
  have hRP : R * P = R := by
    have hSP : Sm * P = Sm := by
      refine EndBox.ext ?_
      rw [EndBox.val_mul, hSm, EndBox.val_of, hPdef, EndBox.val_addStrand, map_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun e he => (hTr e he).2
    rw [hRdef, sub_mul, hP.isIdempotentElem.eq, hSP]
  have hkill : ∀ f : S.Dart, S.src f = ⟨k, a⟩ →
      K.act (k + 1) (k + 1) (EndBox.val R) (S.edge f) = 0 := by
    intro f hf
    have hm : S.edge f ∈ K.gr false (k + 1 + (S.tgt f).1) := by
      have h := S.edge_mem f
      rwa [hf] at h
    have h1 : K.act (k + 1) (k + 1) (∑ e ∈ darts S ⟨k, a⟩,
        K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e))) (S.edge f) = S.edge f := by
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single f]
      · have h := S.adj_edge_edge (e := f) rfl
        have h2 := S.adj_edge_mem f
        rw [hf] at h h2
        rw [K.act_assoc hm h2 hm, h, if_pos rfl]
        have h3 := S.edge_proj f
        rwa [hf] at h3
      · intro e he hne
        have hs : S.src e = ⟨k, a⟩ := (mem_darts S).1 he
        have h := S.adj_edge_edge (hs.trans hf.symm)
        have h1 := S.edge_mem e
        have h2 := S.adj_edge_mem e
        rw [hs] at h h1 h2
        rw [K.act_assoc h1 h2 hm, h, if_neg hne, map_zero]
      · exact fun h => (h ((mem_darts S).2 hf)).elim
    have h2 : K.act k k (EndBox.val (S.rep k a)) (S.edge f) = S.edge f := by
      have h := S.proj_edge f
      rw [hf] at h
      exact h
    rw [hRdef, map_sub, map_sub, LinearMap.sub_apply, hPdef, EndBox.val_addStrand,
      K.cup_act (r := (S.tgt f).1) (EndBox.val_mem _) hm, hSm, EndBox.val_of]
    exact sub_eq_zero.mpr (h2.trans h1.symm)
  have hin := S.act_proj_through_eq_zero a (EndBox.val_mem R) hkill
  obtain ⟨N, e, he, -, hsum⟩ := (EndBox.isPosTrace (K := K) (k + 1)).exists_decomposition hP
  rw [← hRP, ← hsum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hei : EndBox.val (e i) ∈ K.through (k + 1)
  · refine EndBox.ext ?_
    rw [← (he i).2.1, EndBox.val_mul, EndBox.val_mul, map_zero]
    exact hin _ hei
  obtain ⟨b, u, hu, hu'⟩ := S.exhaust (k + 1) (e i) (he i).1 hei
  have hue : u * e i = u := (EndBox.isPosTrace (k + 1)).mul_eq_self (he i).1.1 hu
  have hru : S.rep (k + 1) b * u = u :=
    (EndBox.isPosTrace (k + 1)).mul_eq_self_left (S.minimal (k + 1) b).1 hu'
  have hmem : star u ∈ corner P (S.rep (k + 1) b) := by
    rw [mem_corner_iff hP.isIdempotentElem (S.minimal (k + 1) b).1.isIdempotentElem]
    have h1 := congrArg star hue
    have h2 := congrArg star hru
    rw [star_mul, (he i).1.1.isSelfAdjoint.star_eq] at h1
    rw [star_mul, (S.minimal (k + 1) b).1.isSelfAdjoint.star_eq] at h2
    exact ⟨by rw [← h1, ← mul_assoc, (he i).2.1], h2⟩
  have hRu : R * star u = 0 := by
    rw [hPdef, ← (S.isFrame_edgeBox a b).span_eq (S.minimal _ _).2.1 (Fintype.card_fin _)] at hmem
    generalize star u = x at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine EndBox.ext ?_
      rw [EndBox.val_mul, map_zero]
      exact hkill (.inl ⟨⟨k, a⟩, b, j⟩) rfl
    | zero => exact mul_zero _
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [mul_smul_comm, hx, smul_zero]
  rw [← hu, ← mul_assoc, hRu, zero_mul]

/-- The weights of the neighbours of a vertex add up to the loop value times its own weight. -/
theorem sum_darts_lam (v : Σ n, Vtx n) :
    ∑ e ∈ darts S v, S.lam (S.tgt e) = K.δ * S.lam v := by
  classical
  have h := congrArg (K.coeff ∘ₗ K.contract 0 (v.1 + 1)) (sum_darts S v)
  rw [map_sum, Finset.sum_congr rfl fun e he => show _ = (S.lam (S.tgt e) : ℂ) from ?_] at h
  · rw [LinearMap.comp_apply, K.contract_add v.1 1 0 (K.cup v.1 (S.proj v)), Nat.zero_add,
      SliceCalculus.contract_succ, SliceCalculus.contract_zero,
      K.cap_cup_self (S.proj_mem v) (Nat.le_add_right _ _), map_smul, map_smul, S.trace_proj,
      smul_eq_mul] at h
    exact_mod_cast h
  · obtain rfl := (mem_darts S).1 he
    rw [LinearMap.comp_apply, K.contract_act_comm (S.dep_parity e) (S.edge_mem e)
      (S.adj_edge_mem e), S.adj_edge_edge (e := e) rfl, if_pos rfl, S.trace_proj]

/-! ### Composites -/

/-- Associativity when some strings of the second box stay inputs. -/
theorem act_assoc_right {c b m a r : ℕ} {f g y : W false} (hf : f ∈ K.gr false (c + m + b))
    (hg : g ∈ K.gr false (b + a)) (hy : y ∈ K.gr false (a + m + r)) :
    K.act c (a + m) (K.act (c + m) b f g) y = K.act c (b + m) f (K.act b a g y) := by
  induction m generalizing c r with
  | zero => exact K.act_assoc hf hg hy
  | succ m ih =>
    have h := ih (c := c + 1) (r := r + 1) (K.mem_of_eq hf (by omega))
      (K.mem_of_eq hy (by omega))
    rw [show c + 1 + m = c + (m + 1) by omega] at h
    rw [show a + (m + 1) = a + m + 1 from rfl, SliceCalculus.act_succ, h]
    rfl

/-! ### The box of a walk -/

open DartWalk

/-- The box of a walk from `v`. -/
def walkBox : (Σ n, Vtx n) → List S.Dart → W false
  | v, [] => S.proj v
  | _, e :: l => K.act ((S.src e).1 + 1) (S.tgt e).1 (S.edge e) (walkBox (S.tgt e) l)

variable {S}

/-- The box of a walk is the box of its first dart followed by the box of the remaining walk. -/
theorem walkBox_cons (v : Σ n, Vtx n) (e : S.Dart) (l : List S.Dart) :
    walkBox S v (e :: l) =
      K.act ((S.src e).1 + 1) (S.tgt e).1 (S.edge e) (walkBox S (S.tgt e) l) := rfl

variable {v : Σ n, Vtx n} {l l' : List S.Dart}

/-- The box of a walk has an even number of marked points. -/
theorem even_walk (h : IsWalk S.src S.tgt v l) :
    Even (v.1 + l.length + (endV S.tgt v l).1) := by
  induction l generalizing v with
  | nil => exact ⟨_, rfl⟩
  | cons e l ih =>
    obtain ⟨rfl, hl⟩ := (isWalk_cons v e l).mp h
    have h1 := S.dep_parity e
    have h2 := ih hl
    rw [endV_cons, List.length_cons]
    rw [Nat.even_iff] at h1 h2 ⊢
    omega

/-- The box of a walk has the string count of its start, its length and its end together. -/
theorem walkBox_mem (h : IsWalk S.src S.tgt v l) :
    walkBox S v l ∈ K.gr false (v.1 + l.length + (endV S.tgt v l).1) := by
  induction l generalizing v with
  | nil => exact S.proj_mem v
  | cons e l ih =>
    obtain ⟨rfl, hl⟩ := (isWalk_cons v e l).mp h
    rw [endV_cons, walkBox_cons]
    refine K.mem_of_eq (K.act_mem (r := l.length + (endV S.tgt (S.tgt e) l).1) (S.edge_mem e)
      (K.mem_of_eq (ih hl) (by omega))) ?_
    rw [List.length_cons]
    omega

/-- The reflected box of a walk has the strings of the box, with those of the end first. -/
theorem adj_walkBox_mem (h : IsWalk S.src S.tgt v l) :
    K.adj (walkBox S v l) ∈ K.gr false ((endV S.tgt v l).1 + (v.1 + l.length)) :=
  K.mem_of_eq (K.adj_mem (walkBox_mem h)) (by omega)

/-- The box of a walk is absorbed by the projection at its start. -/
theorem proj_walkBox (h : IsWalk S.src S.tgt v l) :
    K.act v.1 v.1 (S.proj v) (walkBox S v l) = walkBox S v l := by
  cases l with
  | nil => exact S.proj_act v
  | cons e l =>
    obtain ⟨rfl, hl⟩ := (isWalk_cons v e l).mp h
    rw [walkBox_cons, ← K.act_assoc_add (S.proj_mem _) (S.edge_mem e)
      (r := l.length + (endV S.tgt (S.tgt e) l).1)
      (K.mem_of_eq (walkBox_mem hl) (by omega)), S.proj_edge]

/-- The box of a walk absorbs the projection at its end. -/
theorem walkBox_proj (h : IsWalk S.src S.tgt v l) :
    K.act (v.1 + l.length) (endV S.tgt v l).1 (walkBox S v l) (S.proj (endV S.tgt v l)) =
      walkBox S v l := by
  induction l generalizing v with
  | nil => exact S.proj_act v
  | cons e l ih =>
    obtain ⟨rfl, hl⟩ := (isWalk_cons v e l).mp h
    have h1 := K.act_assoc_add (c := (S.src e).1 + 1) (b := (S.tgt e).1) (m := l.length)
      (S.edge_mem e) (walkBox_mem hl) (S.proj_mem (endV S.tgt (S.tgt e) l))
    rw [endV_cons, walkBox_cons, List.length_cons,
      show (S.src e).1 + (l.length + 1) = (S.src e).1 + 1 + l.length by omega, h1, ih hl]

/-- The reflected box of a walk acts dart by dart. -/
theorem adj_walkBox_cons {e : S.Dart} (hl : IsWalk S.src S.tgt (S.tgt e) l) {r : ℕ} {y : W false}
    (hy : y ∈ K.gr false ((S.src e).1 + 1 + l.length + r)) :
    K.act (endV S.tgt (S.tgt e) l).1 ((S.src e).1 + 1 + l.length)
        (K.adj (walkBox S (S.src e) (e :: l))) y =
      K.act (endV S.tgt (S.tgt e) l).1 ((S.tgt e).1 + l.length)
        (K.adj (walkBox S (S.tgt e) l))
        (K.act (S.tgt e).1 ((S.src e).1 + 1) (K.adj (S.edge e)) y) := by
  have hpar := even_walk hl
  have hm := K.mem_of_eq (walkBox_mem hl)
    (show _ = (S.tgt e).1 + (l.length + (endV S.tgt (S.tgt e) l).1) by omega)
  rw [walkBox_cons, K.adj_act (by convert hpar using 1; omega) (S.edge_mem e) hm,
    Nat.add_comm l.length]
  exact act_assoc_right (K.mem_of_eq (K.adj_mem hm) (by omega)) (S.adj_edge_mem e) hy

/-- Applying the reflected box of a dart to the box of a walk removes its first dart, when the
darts agree, and gives zero otherwise. -/
theorem adj_edge_walkBox [DecidableEq S.Dart] {e f : S.Dart} (he : S.src f = S.src e)
    (hl : IsWalk S.src S.tgt (S.tgt f) l) :
    K.act (S.tgt e).1 ((S.src e).1 + 1) (K.adj (S.edge e)) (walkBox S (S.src f) (f :: l)) =
      if e = f then walkBox S (S.tgt e) l else 0 := by
  rw [walkBox_cons, he, ← K.act_assoc (S.adj_edge_mem e) (he ▸ S.edge_mem f)
    (r := l.length + (endV S.tgt (S.tgt f) l).1) (K.mem_of_eq (walkBox_mem hl) (by omega)),
    S.adj_edge_edge he.symm]
  split_ifs with h
  · subst h
    exact proj_walkBox hl
  · rw [map_zero, LinearMap.zero_apply]

/-- The boxes of the walks of one length from a vertex are orthonormal. -/
theorem adj_walkBox_walkBox [DecidableEq S.Dart] (h : IsWalk S.src S.tgt v l)
    (h' : IsWalk S.src S.tgt v l') (hlen : l.length = l'.length) :
    K.act (endV S.tgt v l).1 (v.1 + l.length) (K.adj (walkBox S v l)) (walkBox S v l') =
      if l = l' then S.proj (endV S.tgt v l) else 0 := by
  induction l generalizing v l' with
  | nil =>
    obtain rfl : l' = [] := List.length_eq_zero_iff.mp hlen.symm
    rw [if_pos rfl]
    exact (congrArg (fun x => K.act v.1 v.1 x (S.proj v)) (S.adj_proj v)).trans (S.proj_act v)
  | cons e l ih =>
    cases l' with
    | nil => simp at hlen
    | cons f l' =>
      obtain ⟨rfl, hl⟩ := (isWalk_cons v e l).mp h
      obtain ⟨hf, hl'⟩ := (isWalk_cons _ f l').mp h'
      have hlen' : l.length = l'.length := by simpa using hlen
      rw [endV_cons, List.length_cons,
        show (S.src e).1 + (l.length + 1) = (S.src e).1 + 1 + l.length by omega,
        adj_walkBox_cons hl (r := (endV S.tgt (S.tgt f) l').1) (K.mem_of_eq (walkBox_mem h') (by
          rw [List.length_cons, endV_cons]; omega))]
      conv_lhs => rw [← hf]
      rw [hf, show walkBox S (S.src e) (f :: l') = walkBox S (S.src f) (f :: l') from rfl,
        adj_edge_walkBox hf hl']
      by_cases hef : e = f
      · subst hef
        rw [if_pos rfl, ih hl hl' hlen']
        by_cases hll : l = l' <;> simp [hll]
      · rw [if_neg hef, map_zero, if_neg fun h => hef (List.cons.inj h).1]

/-! ### Every box is a combination of boxes of walks -/

variable (S)

open Classical in
/-- The walks of `n` darts from a vertex. -/
def walks : (Σ n, Vtx n) → ℕ → Finset (List S.Dart)
  | _, 0 => {[]}
  | v, n + 1 => (darts S v).biUnion fun e => (walks (S.tgt e) n).image (e :: ·)

variable {S}

/-- These are exactly the walks of this length. -/
theorem mem_walks {n : ℕ} : l ∈ walks S v n ↔ l.length = n ∧ IsWalk S.src S.tgt v l := by
  induction n generalizing v l with
  | zero => cases l <;> simp [walks]
  | succ n ih =>
    cases l with
    | nil => simp [walks]
    | cons e l =>
      simp only [walks, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq, mem_darts,
        List.length_cons, isWalk_cons]
      constructor
      · rintro ⟨f, hf, l', hl', rfl, rfl⟩
        exact ⟨congrArg (· + 1) (ih.1 hl').1, hf, (ih.1 hl').2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨e, h2, l, ih.2 ⟨by omega, h3⟩, rfl, rfl⟩

/-- A sum over walks, taken first over their first dart. -/
theorem sum_walks_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List S.Dart → M) :
    ∑ l ∈ walks S v (n + 1), f l = ∑ e ∈ darts S v, ∑ l ∈ walks S (S.tgt e) n, f (e :: l) := by
  classical
  rw [walks, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_image fun a _ b _ h => (List.cons.inj h).2]
  · intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro x ⟨y, -, rfl⟩ ⟨z, -, hz⟩
    exact hab (List.cons.inj hz).1.symm

/-- A box absorbed by the projection of a vertex is expanded in the boxes of the walks from this
vertex. -/
theorem sum_walkBox {n r : ℕ} {y : W false} (hy : y ∈ K.gr false (v.1 + n + r))
    (hv : K.act v.1 v.1 (S.proj v) y = y) :
    ∑ l ∈ walks S v n, K.act (v.1 + n) (endV S.tgt v l).1 (walkBox S v l)
      (K.act (endV S.tgt v l).1 (v.1 + n) (K.adj (walkBox S v l)) y) = y := by
  induction n generalizing v y with
  | zero =>
    rw [walks, Finset.sum_singleton]
    show K.act v.1 v.1 (S.proj v) (K.act v.1 v.1 (K.adj (S.proj v)) y) = y
    rw [S.adj_proj, hv, hv]
  | succ n ih =>
    have hy' : y ∈ K.gr false (v.1 + 1 + (n + r)) := K.mem_of_eq hy (by omega)
    rw [sum_walks_succ]
    have step : ∀ e ∈ darts S v, ∑ l ∈ walks S (S.tgt e) n,
        K.act (v.1 + (n + 1)) (endV S.tgt v (e :: l)).1 (walkBox S v (e :: l))
          (K.act (endV S.tgt v (e :: l)).1 (v.1 + (n + 1)) (K.adj (walkBox S v (e :: l))) y) =
        K.act (v.1 + 1) (v.1 + 1)
          (K.act (v.1 + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e))) y := by
      intro e he
      obtain rfl := (mem_darts S).1 he
      have hz : K.act (S.tgt e).1 ((S.src e).1 + 1) (K.adj (S.edge e)) y ∈
          K.gr false ((S.tgt e).1 + n + r) :=
        K.mem_of_eq (K.act_mem (S.adj_edge_mem e) hy') (by omega)
      have hz' : K.act (S.tgt e).1 (S.tgt e).1 (S.proj (S.tgt e))
          (K.act (S.tgt e).1 ((S.src e).1 + 1) (K.adj (S.edge e)) y) =
            K.act (S.tgt e).1 ((S.src e).1 + 1) (K.adj (S.edge e)) y := by
        rw [← K.act_assoc (S.proj_mem _) (S.adj_edge_mem e) hy', S.proj_adj_edge]
      rw [K.act_assoc (S.edge_mem e) (S.adj_edge_mem e) hy', ← ih hz hz', map_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨rfl, hw⟩ := mem_walks.1 hl
      rw [endV_cons, show (S.src e).1 + (l.length + 1) = (S.src e).1 + 1 + l.length by omega,
        adj_walkBox_cons hw (r := r) (K.mem_of_eq hy (by omega)), walkBox_cons]
      exact K.act_assoc_add (S.edge_mem e) (walkBox_mem hw)
        (K.act_mem (adj_walkBox_mem hw) hz)
    rw [Finset.sum_congr rfl step, ← LinearMap.sum_apply, ← map_sum, sum_darts,
      K.cup_act (S.proj_mem v) hy', hv]

/-! ### Matrix units -/

variable (S) in
/-- The box that runs along `l'` backwards and then along `l`. -/
def walkUnit (v : Σ n, Vtx n) (l l' : List S.Dart) : W false :=
  K.act (v.1 + l.length) (endV S.tgt v l).1 (walkBox S v l) (K.adj (walkBox S v l'))

/-- If two walks end at one vertex, the reflected box of the second may be read from the end of the
first. -/
theorem adj_walkBox_mem_of_end (h' : IsWalk S.src S.tgt v l')
    (hend : endV S.tgt v l = endV S.tgt v l') :
    K.adj (walkBox S v l') ∈ K.gr false ((endV S.tgt v l).1 + (v.1 + l'.length)) :=
  hend ▸ adj_walkBox_mem h'

/-- The box of a pair of walks with a common end has the strings of the start and of the steps of
both walks. -/
theorem walkUnit_mem (h : IsWalk S.src S.tgt v l) (h' : IsWalk S.src S.tgt v l')
    (hend : endV S.tgt v l = endV S.tgt v l') :
    walkUnit S v l l' ∈ K.gr false (v.1 + l.length + (v.1 + l'.length)) :=
  K.act_mem (walkBox_mem h) (adj_walkBox_mem_of_end h' hend)

/-- The projection at the end is absorbed by the reflected box. -/
theorem proj_adj_walkBox (h : IsWalk S.src S.tgt v l) :
    K.act (endV S.tgt v l).1 (endV S.tgt v l).1 (S.proj (endV S.tgt v l))
      (K.adj (walkBox S v l)) = K.adj (walkBox S v l) := by
  conv_rhs => rw [← walkBox_proj h, K.adj_act ⟨_, rfl⟩ (walkBox_mem h) (S.proj_mem _), S.adj_proj]

/-- The adjoint of the box of a pair of walks is the box of the pair in the other order. -/
theorem adj_walkUnit (h : IsWalk S.src S.tgt v l) (h' : IsWalk S.src S.tgt v l')
    (hend : endV S.tgt v l = endV S.tgt v l') :
    K.adj (walkUnit S v l l') = walkUnit S v l' l := by
  have hpar := even_walk h'
  rw [walkUnit, K.adj_act (by rw [hend]; convert hpar using 1; omega) (walkBox_mem h)
    (adj_walkBox_mem_of_end h' hend), K.adj_adj, hend]
  rfl

/-- The boxes of pairs of walks multiply like matrix units. -/
theorem walkUnit_act [DecidableEq S.Dart] {n : ℕ} {k k' : List S.Dart}
    (h : IsWalk S.src S.tgt v l) (h' : IsWalk S.src S.tgt v l') (hk : IsWalk S.src S.tgt v k)
    (hk' : IsWalk S.src S.tgt v k') (hend : endV S.tgt v l = endV S.tgt v l')
    (hend' : endV S.tgt v k = endV S.tgt v k') (hl : l.length = n) (hl' : l'.length = n)
    (hkn : k.length = n) (hkn' : k'.length = n) :
    K.act (v.1 + n) (v.1 + n) (walkUnit S v l l') (walkUnit S v k k') =
      if l' = k then walkUnit S v l k' else 0 := by
  subst hl
  have hu := walkUnit_mem hk hk' hend'
  rw [hkn, hkn'] at hu
  have h1 := K.act_assoc (r := v.1 + l.length) (walkBox_mem h)
    (hl' ▸ adj_walkBox_mem_of_end h' hend) hu
  have h2 := K.act_assoc (r := v.1 + l.length) (c := (endV S.tgt v l).1) (b := v.1 + l.length)
    (hl' ▸ adj_walkBox_mem_of_end h' hend) (hkn ▸ walkBox_mem hk)
    (hkn' ▸ adj_walkBox_mem_of_end hk' hend')
  have h3 := adj_walkBox_walkBox h' hk (hl'.trans hkn.symm)
  rw [← hend, hl'] at h3
  rw [show walkUnit S v l l' = K.act (v.1 + l.length) (endV S.tgt v l).1 (walkBox S v l)
    (K.adj (walkBox S v l')) from rfl, h1, show walkUnit S v k k' = K.act (v.1 + l.length)
      (endV S.tgt v k).1 (walkBox S v k) (K.adj (walkBox S v k')) by rw [walkUnit, hkn], ← h2, h3]
  split_ifs with he
  · subst he
    rw [hend, hend', proj_adj_walkBox hk']
    rw [walkUnit, hend, hend']
  · rw [map_zero, LinearMap.zero_apply, map_zero]

/-- Every box absorbed by the projection of a vertex on both sides is a combination of the boxes
of pairs of walks. -/
theorem mem_span_walkUnit {n : ℕ} {y : W false} (hy : y ∈ K.gr false (v.1 + n + (v.1 + n)))
    (h1 : K.act v.1 v.1 (S.proj v) y = y) (h2 : K.act v.1 v.1 (S.proj v) (K.adj y) = K.adj y) :
    y ∈ Submodule.span ℂ {x | ∃ l ∈ walks S v n, ∃ l' ∈ walks S v n,
      endV S.tgt v l = endV S.tgt v l' ∧ walkUnit S v l l' = x} := by
  rw [← sum_walkBox hy h1]
  refine Submodule.sum_mem _ fun l hl => ?_
  obtain ⟨hln, hw⟩ := mem_walks.1 hl
  subst hln
  set w := endV S.tgt v l with hwdef
  set z := K.act w.1 (v.1 + l.length) (K.adj (walkBox S v l)) y with hz
  have hzm : z ∈ K.gr false (w.1 + (v.1 + l.length)) := K.act_mem (adj_walkBox_mem hw) hy
  have hpar : Even (v.1 + l.length + w.1) := even_walk hw
  have hpar2 : Even (v.1 + l.length + (v.1 + l.length)) := ⟨_, rfl⟩
  have hza : K.adj z = K.act (v.1 + l.length) (v.1 + l.length) (K.adj y) (walkBox S v l) := by
    rw [hz, K.adj_act hpar2 (adj_walkBox_mem hw) hy, K.adj_adj]
  have hzv : K.act v.1 v.1 (S.proj v) (K.adj z) = K.adj z := by
    rw [hza, ← K.act_assoc_add (c := v.1) (b := v.1) (m := l.length) (S.proj_mem v)
      (K.adj_mem hy) (walkBox_mem hw), h2]
  have hzw : K.act w.1 w.1 (S.proj w) z = z := by
    rw [hz, ← K.act_assoc (S.proj_mem w) (adj_walkBox_mem hw) hy, proj_adj_walkBox hw]
  rw [← K.adj_adj z, ← sum_walkBox (n := l.length) (r := w.1)
    (K.mem_of_eq (K.adj_mem hzm) (by omega)) hzv, map_sum, map_sum]
  refine Submodule.sum_mem _ fun l' hl' => ?_
  obtain ⟨hln', hw'⟩ := mem_walks.1 hl'
  set w' := endV S.tgt v l' with hwdef'
  have hzm' : K.adj z ∈ K.gr false (v.1 + l'.length + w.1) :=
    K.mem_of_eq (K.adj_mem hzm) (by omega)
  set x := K.act w'.1 (v.1 + l.length) (K.adj (walkBox S v l')) (K.adj z) with hx
  have hxm : x ∈ K.gr false (w'.1 + w.1) := by
    rw [hx, ← hln']
    exact K.act_mem (adj_walkBox_mem hw') hzm'
  have hpar' : Even (v.1 + l'.length + w'.1) := even_walk hw'
  have hpx : Even (w'.1 + w.1) := by
    rw [Nat.even_iff] at hpar hpar' ⊢
    omega
  have hxl : K.act w'.1 w'.1 (S.proj w') x = x := by
    rw [hx, ← hln', ← K.act_assoc (S.proj_mem w') (adj_walkBox_mem hw') hzm',
      proj_adj_walkBox hw']
  have hxr : K.act w'.1 w.1 x (S.proj w) = x := by
    have e1 : K.act (v.1 + l'.length) w.1 (K.adj z) (S.proj w) = K.adj z := by
      have := congrArg K.adj hzw
      rw [K.adj_act (by convert hpar using 1; omega) (S.proj_mem w) hzm, S.adj_proj] at this
      rwa [hln']
    rw [hx, ← hln', K.act_assoc (adj_walkBox_mem hw') hzm' (S.proj_mem w), e1]
  by_cases hne : w' = w
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, x = c • S.proj w' := by
      rw [← hne] at hxm hxr
      exact ⟨_, S.scalar w' x hxm hxl hxr⟩
    have e2 : K.act (v.1 + l.length) w'.1 (walkBox S v l') x = c • walkBox S v l' := by
      rw [hc, map_smul, ← hln']
      exact congrArg (c • ·) (walkBox_proj hw')
    rw [e2, map_smulₛₗ, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, l', hl', hne.symm, rfl⟩)
  · rw [S.schur w' w x hpx hxm hxl hxr hne, map_zero, map_zero, map_zero]
    exact Submodule.zero_mem _

end Checks.PrincipalGraph

end
