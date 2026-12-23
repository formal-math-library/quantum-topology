/-
Cubulating a hyperbolic group from its actions on trees.
-/
import Canon.Lemmas.CubeComplex.Cubulation.Subgroups
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cubulation from finitely many trees

Let a word-hyperbolic group act on finitely many trees with quasiconvex edge stabilisers, so that
the stabilisers of a node in each tree meet in a finite group. Each edge cuts the group in two by
the side of the orbit of a base node. These walls separate every bi-infinite geodesic deeply:
along a geodesic where they fail, every edge between the orbit images of the start and of a later
point is within bounded distance of one of the two, so the later points lie in finitely many
cosets of an intersection of node stabilisers. Hence the group acts properly and cocompactly on a
halfspace system.

## Main results

* `CubeComplex.WallFamily.exists_deep_edgeSide`: deep separation by the edges of the trees.
* `CubeComplex.WallFamily.exists_halfspaceSystem_of_trees`: the cubulation.
-/

open SimpleGraph MulAction
open scoped Pointwise

/-- In a tree a walk changes the nearer end of an edge only along that edge. -/
theorem SimpleGraph.IsTree.eq_of_dist_lt {α : Type*} {T : SimpleGraph α} (hT : T.IsTree)
    {x y a b : α} (hxy : T.Adj x y) (hab : T.Adj a b) (hx : T.dist x a < T.dist x b)
    (hy : ¬T.dist y a < T.dist y b) : x = a ∧ y = b := by
  have hc := hT.connected
  have hya := hT.dist_ne_of_adj y hab
  have h₁ := hc.dist_triangle (u := y) (v := x) (w := a)
  have h₂ := hc.dist_triangle (u := x) (v := y) (w := b)
  have h₃ := hc.dist_triangle (u := x) (v := a) (w := b)
  have h₄ := hc.dist_triangle (u := y) (v := b) (w := a)
  have e₁ : T.dist x y = 1 := dist_eq_one_iff_adj.2 hxy
  have e₂ : T.dist a b = 1 := dist_eq_one_iff_adj.2 hab
  rw [dist_comm (u := y) (v := x), e₁] at h₁
  rw [dist_comm (u := b) (v := a), e₂] at h₄
  obtain hn | hn := Nat.eq_zero_or_pos (T.dist x a)
  · exact ⟨hc.dist_eq_zero_iff.1 hn, hc.dist_eq_zero_iff.1 (by omega)⟩
  exfalso
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x a
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist y b
  have hp' : (p.concat hab).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat, hp]; omega)
  have hq' : (Walk.cons hxy q).IsPath :=
    Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_cons, hq]; omega)
  have e : p.getVert 1 = y := by
    have h := congrArg (fun w : T.Path x b => w.1.getVert 1)
      ((hT.isAcyclic.subsingleton_path x b).elim ⟨_, hp'⟩ ⟨_, hq'⟩)
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h
    rw [Walk.concat_eq_append, Walk.getVert_append, hp] at h
    split_ifs at h with h'
    · exact h
    · rw [show 1 - T.dist x a = 0 by omega, Walk.getVert_zero] at h
      rw [show 1 = p.length by omega, Walk.getVert_length, h]
  obtain ⟨-, h⟩ := p.dist_getVert_of_length_eq_dist hp hc (i := 1) (by omega)
  rw [e, hp] at h
  omega

namespace CubeComplex.WallFamily

/-- The elements carrying the base node nearer to `a` than to `b`. -/
def edgeSide (G : Type*) {α : Type*} [Group G] [MulAction G α] (T : SimpleGraph α) (o a b : α) :
    Set G :=
  {g | T.dist (g • o) a < T.dist (g • o) b}

variable {G : Type*} [Group G] {S : Set G}

section Tree

variable {α : Type*} [MulAction G α] {T : SimpleGraph α}
  (hadj : ∀ (g : G) (a b : α), T.Adj a b → T.Adj (g • a) (g • b))

include hadj in
/-- A translate of the side of an edge is the side of the translated edge. -/
theorem smul_edgeSide (hT : T.IsTree) (o : α) (g : G) (a b : α) :
    g • edgeSide G T o a b = edgeSide G T o (g • a) (g • b) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [edgeSide, Set.mem_ofPred_eq, smul_eq_mul, mul_smul]
  rw [← dist_smul hadj hT.connected g (g⁻¹ • x • o) a,
    ← dist_smul hadj hT.connected g (g⁻¹ • x • o) b, smul_inv_smul]

/-- A walk between the two sides of an edge contains both its ends. -/
theorem mem_support_of_sides (hT : T.IsTree) {x y a b : α} (hab : T.Adj a b) (p : T.Walk x y)
    (h : ¬(T.dist x a < T.dist x b ↔ T.dist y a < T.dist y b)) :
    a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => exact absurd Iff.rfl h
  | @cons u w z huw p ih =>
    by_cases hw : T.dist u a < T.dist u b ↔ T.dist w a < T.dist w b
    · obtain ⟨h₁, h₂⟩ := ih fun h' => h (hw.trans h')
      exact ⟨by simp [h₁], by simp [h₂]⟩
    · by_cases hu : T.dist u a < T.dist u b
      · obtain ⟨rfl, rfl⟩ := hT.eq_of_dist_lt huw hab hu fun h' => hw ⟨fun _ => h', fun _ => hu⟩
        exact ⟨by simp, by simp⟩
      · have hw' : T.dist w a < T.dist w b := by
          by_contra h'
          exact hw ⟨fun h'' => absurd h'' hu, fun h'' => absurd h'' h'⟩
        obtain ⟨rfl, rfl⟩ := hT.eq_of_dist_lt huw.symm hab hw' hu
        exact ⟨by simp, by simp⟩

include hadj in
/-- Finitely many edges have all frontiers up to translation. -/
theorem exists_finite_frontier_edges (hT : T.IsTree) (hfin : S.Finite) (o : α) :
    ∃ E : Set (α × α), E.Finite ∧ ∀ a b, T.Adj a b →
      ∀ g ∈ frontier (mulCayley S) (edgeSide G T o a b), (g⁻¹ • a, g⁻¹ • b) ∈ E := by
  classical
  choose w hw using fun s : G => hT.connected.exists_walk_length_eq_dist o (s • o)
  refine ⟨⋃ s ∈ S ∪ S⁻¹, {x | x ∈ (w s).support} ×ˢ {x | x ∈ (w s).support},
    (hfin.union hfin.inv).biUnion fun s _ => (List.finite_toSet _).prod (List.finite_toSet _),
    fun a b hab g hg => ?_⟩
  obtain ⟨h, hgh, hside⟩ := hg
  obtain ⟨-, s, hs, e⟩ := (mulCayley_adj' S g h).1 hgh
  obtain ⟨s', hs', rfl⟩ : ∃ s' ∈ S ∪ S⁻¹, g * s' = h := by
    rcases e with rfl | rfl
    · exact ⟨s, Or.inl hs, rfl⟩
    · exact ⟨s⁻¹, Or.inr (by simpa using hs), by simp⟩
  have hab' : T.Adj (g⁻¹ • a) (g⁻¹ • b) := hadj _ _ _ hab
  have hside' : ¬(T.dist o (g⁻¹ • a) < T.dist o (g⁻¹ • b) ↔
      T.dist (s' • o) (g⁻¹ • a) < T.dist (s' • o) (g⁻¹ • b)) := by
    simp only [edgeSide, Set.mem_ofPred_eq, mul_smul] at hside
    rwa [← dist_smul hadj hT.connected g o, ← dist_smul hadj hT.connected g o,
      ← dist_smul hadj hT.connected g (s' • o), ← dist_smul hadj hT.connected g (s' • o),
      smul_inv_smul, smul_inv_smul]
  exact Set.mem_iUnion₂.2 ⟨s', hs', mem_support_of_sides hT hab' (w s') hside'⟩

include hadj in
/-- When no edge separates two points of a sequence deeply, each later image of the base node is
carried into finitely many nodes from one finite set, near the point. -/
theorem exists_finite_keys (hT : T.IsTree) (hS : Subgroup.closure S = ⊤) (hfin : S.Finite)
    (o : α) (R : ℕ) (γ : ℕ → G)
    (hflat : ∀ (a b : α) (i : ℕ), T.Adj a b → γ 0 ∈ edgeSide G T o a b →
      γ i ∉ edgeSide G T o a b → Deep (mulCayley S) R (edgeSide G T o a b) (γ 0) →
      ¬Deep (mulCayley S) R (edgeSide G T o a b) (γ i)) :
    ∃ W A : Set α, W.Finite ∧ A.Finite ∧ ∀ i, ∃ w ∈ W, ∃ a ∈ A,
      ∃ y ∈ {y : G | (mulCayley S).dist 1 y ≤ R}, (γ i * y) • a = w := by
  obtain ⟨E, hE, hEfr⟩ := exists_finite_frontier_edges hadj hT hfin o
  have hball := finite_setOf_dist_mulCayley_le hS hfin
  refine ⟨insert (γ 0 • o) (⋃ g ∈ {g | (mulCayley S).dist (γ 0) g ≤ R},
      (fun e : α × α => g • e.2) '' E), insert o (Prod.fst '' E),
    ((hball _ R).biUnion fun g _ => hE.image _).insert _, (hE.image _).insert _, fun i => ?_⟩
  suffices h : ∀ {x z : α} (p : T.Walk x z), z = γ i • o → p.length = T.dist x z →
      T.dist (γ 0 • o) x + p.length = T.dist (γ 0 • o) z →
      x ∈ insert (γ 0 • o) (⋃ g ∈ {g | (mulCayley S).dist (γ 0) g ≤ R},
        (fun e : α × α => g • e.2) '' E) → _ by
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist (γ 0 • o) (γ i • o)
    exact h p rfl hp (by simp [hp]) (Set.mem_insert _ _)
  intro x z p
  induction p with
  | @nil u =>
    intro hu _ _ hW
    exact ⟨u, hW, o, Set.mem_insert _ _, 1, by simp, by rw [mul_one, hu]⟩
  | @cons x u z hxu p ih =>
    intro hz hlen hgeo hW
    rw [Walk.length_cons] at hlen hgeo
    have h₁ := hT.connected.dist_triangle (u := x) (v := u) (w := z)
    have h₂ := dist_le p
    have h₃ := hT.connected.dist_triangle (u := γ 0 • o) (v := u) (w := z)
    have h₄ := hT.connected.dist_triangle (u := γ 0 • o) (v := x) (w := u)
    have e : T.dist x u = 1 := dist_eq_one_iff_adj.2 hxu
    have hzx : T.dist z x = T.dist x z := dist_comm
    have hzu : T.dist z u = T.dist u z := dist_comm
    have h0 : γ 0 ∈ edgeSide G T o x u := by
      simp only [edgeSide, Set.mem_ofPred_eq]
      omega
    have hi : γ i ∉ edgeSide G T o x u := by
      simp only [edgeSide, Set.mem_ofPred_eq, ← hz]
      omega
    by_cases hnear : Deep (mulCayley S) R (edgeSide G T o x u) (γ i)
    · have h : ¬Deep (mulCayley S) R (edgeSide G T o x u) (γ 0) := fun hd =>
        hflat x u i hxu h0 hi hd hnear
      simp only [Deep, not_forall, not_lt] at h
      obtain ⟨g, hg, hgR⟩ := h
      exact ih hz (by omega) (by omega) (Set.mem_insert_of_mem _
        (Set.mem_iUnion₂.2 ⟨g, hgR, _, hEfr x u hxu g hg, smul_inv_smul g u⟩))
    · simp only [Deep, not_forall, not_lt] at hnear
      obtain ⟨g, hg, hgR⟩ := hnear
      refine ⟨x, hW, g⁻¹ • x, Set.mem_insert_of_mem _ ⟨_, hEfr x u hxu g hg, rfl⟩,
        (γ i)⁻¹ * g, ?_, by rw [mul_inv_cancel_left, smul_inv_smul]⟩
      rwa [Set.mem_ofPred_eq, ← dist_mulCayley_eq_dist_one hS]

end Tree

variable {τ : Type*} [Finite τ] {α : τ → Type*} [∀ t, MulAction G (α t)]
  {T : ∀ t, SimpleGraph (α t)}

/-- Jointly proper actions on trees separate every bi-infinite geodesic deeply. -/
theorem exists_deep_edgeSide (hS : Subgroup.closure S = ⊤) (hfin : S.Finite)
    (hT : ∀ t, (T t).IsTree)
    (hadj : ∀ t (g : G) (a b : α t), (T t).Adj a b → (T t).Adj (g • a) (g • b))
    (hproper : ∀ v : ∀ t, α t, {g : G | ∀ t, g • v t = v t}.Finite) (o : ∀ t, α t)
    (γ : ℤ → G) (hγ : ∀ a b, ((mulCayley S).dist (γ a) (γ b) : ℤ) = |a - b|) (R : ℕ) :
    ∃ (t : τ) (a b : α t) (i j : ℤ), (T t).Adj a b ∧ γ i ∈ edgeSide G (T t) (o t) a b ∧
      γ j ∉ edgeSide G (T t) (o t) a b ∧
      Deep (mulCayley S) R (edgeSide G (T t) (o t) a b) (γ i) ∧
      Deep (mulCayley S) R (edgeSide G (T t) (o t) a b) (γ j) := by
  by_contra hcon
  choose W A hW hA hkey using fun t => exists_finite_keys (hadj t) (hT t) hS hfin (o t) R
    (fun n : ℕ => γ n) fun a b i hab h0 hi hd0 hdi =>
      hcon ⟨t, a, b, ((0 : ℕ) : ℤ), (i : ℤ), hab, h0, hi, hd0, hdi⟩
  choose w hwW a haA y hy hwa using hkey
  have := fun t => (hW t).to_subtype
  have := fun t => (hA t).to_subtype
  have := (finite_setOf_dist_mulCayley_le hS hfin 1 R).to_subtype
  obtain ⟨key, hinf⟩ := Finite.exists_infinite_fiber fun n : ℕ => fun t =>
    ((⟨w t n, hwW t n⟩, ⟨a t n, haA t n⟩, ⟨y t n, hy t n⟩) :
      W t × A t × {y : G | (mulCayley S).dist 1 y ≤ R})
  obtain ⟨n₀, hn₀⟩ := (Set.infinite_coe_iff.1 hinf).nonempty
  refine Set.infinite_coe_iff.1 hinf
    (((hproper fun t => w t n₀).preimage (f := fun n : ℕ => γ n * (γ n₀)⁻¹) ?_).subset ?_)
  · intro m _ n _ e
    have h := hγ m n
    rw [mul_right_cancel e, SimpleGraph.dist_self, Nat.cast_zero, eq_comm, abs_eq_zero,
      sub_eq_zero] at h
    exact_mod_cast h
  intro n hn t
  have e := congrFun (hn.trans hn₀.symm) t
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
  obtain ⟨e₁, e₂, e₃⟩ := e
  have h₁ := hwa t n
  rw [e₁, e₂, e₃] at h₁
  show (γ n * (γ n₀)⁻¹) • w t n₀ = w t n₀
  conv_lhs => rw [← hwa t n₀]
  rw [← mul_smul, mul_assoc, inv_mul_cancel_left, h₁]

omit [Finite τ] in
/-- The elements carrying one edge to another form a coset of the edge stabiliser. -/
theorem exists_finite_coset_cover {β : Type*} [MulAction G β] {H : Subgroup G} {e : β}
    (hH : ∀ g : G, g • e = e → g ∈ H) {E : Set β} (hE : E.Finite) :
    ∃ B : Set G, B.Finite ∧ ∀ x : G, x⁻¹ • e ∈ E → ∃ h ∈ H, h⁻¹ * x ∈ B := by
  classical
  let c : β → G := fun f => if h : ∃ z : G, z • f = e then h.choose else 1
  refine ⟨c '' E, hE.image c, fun x hx =>
    ⟨x * (c (x⁻¹ • e))⁻¹, hH _ ?_, _, hx, by simp [mul_assoc]⟩⟩
  have hex : ∃ z : G, z • x⁻¹ • e = e := ⟨x, smul_inv_smul x e⟩
  rw [mul_smul, inv_smul_eq_iff.2 (show e = c (x⁻¹ • e) • x⁻¹ • e by
    simp only [c, dif_pos hex]; exact hex.choose_spec.symm), smul_inv_smul]

/-- **Cubulation from trees**: a word-hyperbolic group acting on finitely many trees with
quasiconvex edge stabilisers and jointly finite node stabilisers acts properly and cocompactly on
a halfspace system. -/
theorem exists_halfspaceSystem_of_trees.{u} {G : Type u} [Group G] {S : Set G} {k : ℝ}
    (hS : Subgroup.closure S = ⊤) (hfin : S.Finite) (hk : (mulCayley S).IsCentredHyperbolic k)
    {τ : Type*} [Finite τ] {α : τ → Type*} [∀ t, MulAction G (α t)]
    {T : ∀ t, SimpleGraph (α t)} (hT : ∀ t, (T t).IsTree)
    (hadj : ∀ t (g : G) (a b : α t), (T t).Adj a b → (T t).Adj (g • a) (g • b))
    (hedge : ∀ t (a b : α t), (T t).Adj a b →
      (stabilizer G a ⊓ stabilizer G b).IsQuasiconvex S)
    (hproper : ∀ v : ∀ t, α t, {g : G | ∀ t, g • v t = v t}.Finite) :
    ∃ (V' P' : Type u) (_ : MulAction G V') (_ : MulAction G P')
      (X : CubeComplex.HalfspaceSystem V' P'), Nonempty V' ∧
      (∀ (g : G) {a p b}, X.Step a p b → X.Step (g • a) (g • p) (g • b)) ∧
      Finite (orbitRel.Quotient G V') ∧ (∀ a, {p | ∃ b, X.Step a p b}.Finite) ∧
      ∀ a : V', (stabilizer G a : Set G).Finite := by
  classical
  let o : ∀ t, α t := fun t => (hT t).connected.nonempty.some
  choose E hE hEfr using fun t => exists_finite_frontier_edges (hadj t) (hT t) hfin (o t)
  let ι := Σ t, {e : α t × α t // e ∈ E t ∧ (T t).Adj e.1 e.2 ∧
    (edgeSide G (T t) (o t) e.1 e.2).Nonempty ∧ (edgeSide G (T t) (o t) e.1 e.2)ᶜ.Nonempty}
  have : ∀ t, Finite {e : α t × α t // e ∈ E t ∧ (T t).Adj e.1 e.2 ∧
      (edgeSide G (T t) (o t) e.1 e.2).Nonempty ∧
        (edgeSide G (T t) (o t) e.1 e.2)ᶜ.Nonempty} := fun t =>
    ((hE t).subset fun e (he : e ∈ E t ∧ _) => he.1).to_subtype
  have : Finite ι := inferInstance
  refine exists_halfspaceSystem_of_subgroups hS hfin hk
    (H := fun i : ι => stabilizer G i.2.1.1 ⊓ stabilizer G i.2.1.2)
    (U := fun i : ι => edgeSide G (T i.1) (o i.1) i.2.1.1 i.2.1.2)
    (fun i => ⟨i.2.2.2.2.1, i.2.2.2.2.2⟩) (fun i => hedge _ _ _ i.2.2.2.1) ?_ ?_ ?_
  · intro i h hh
    rw [smul_edgeSide (hadj i.1) (hT i.1), mem_stabilizer_iff.1 hh.1,
      mem_stabilizer_iff.1 hh.2]
  · intro i
    obtain ⟨B, hB, hcov⟩ := exists_finite_coset_cover
      (H := stabilizer G i.2.1.1 ⊓ stabilizer G i.2.1.2) (e := i.2.1)
      (fun g hg => ⟨congrArg Prod.fst hg, congrArg Prod.snd hg⟩) (hE i.1)
    exact ⟨B, hB, fun x hx => hcov x (hEfr i.1 _ _ i.2.2.2.1 x hx)⟩
  · intro γ hγ R
    obtain ⟨t, a, b, i, j, hab, hi, hj, hdi, hdj⟩ :=
      exists_deep_edgeSide hS hfin hT hadj hproper o γ hγ R
    have hne : ∀ g : G, (edgeSide G (T t) (o t) (g • a) (g • b)).Nonempty ∧
        (edgeSide G (T t) (o t) (g • a) (g • b))ᶜ.Nonempty := fun g => by
      rw [← smul_edgeSide (hadj t) (hT t), ← Set.smul_set_compl]
      exact ⟨Set.Nonempty.smul_set ⟨_, hi⟩, Set.Nonempty.smul_set ⟨_, hj⟩⟩
    obtain ⟨g, hg⟩ := nonempty_frontier (connected_mulCayley (S := S) hS) ⟨_, hi⟩ ⟨_, hj⟩
    refine ⟨g, ⟨t, (g⁻¹ • a, g⁻¹ • b), hEfr t a b hab g hg, hadj t _ _ _ hab, hne _⟩, i, j, ?_⟩
    simp only [smul_edgeSide (hadj t) (hT t), smul_inv_smul]
    exact ⟨hi, hj, hdi, hdj⟩

end CubeComplex.WallFamily
