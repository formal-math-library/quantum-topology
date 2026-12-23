/-
Coverings of the surface of a combinatorial map.
-/
import Canon.Lemmas.CombinatorialMap.Realization.Surface
import Canon.Lemmas.LatticeConjectures.Surface.Kills
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Coverings of glued spaces

A space glued from triangles has a covering with the triangles `(x, a)` for the labels `a` in a
group `G`, in which the change of triangle `i` multiplies the label by an element `θ i x`, if these
multiplications cancel around every corner.  A flat function on the darts of a combinatorial map
gives such a covering of its surface.  So a flat function has trivial product along every closed
edge path in a simply connected part of the surface.

## Main results

* `FlagSpace.isQuotientCoveringMap`: the covering.
* `CombinatorialMapB.IsFlat.prod_eq_one_of_isEmbedding`: flat functions on an embedded disc.
* `CombinatorialMapB.isNullHomotopic_of_isEmbedding`: closed edge paths in an embedded disc.
-/

open Set Topology

namespace FlagSpace

variable {Φ G : Type*} [Group G] {σ : Fin 3 → Equiv.Perm Φ} {θ : Fin 3 → Φ → G}

variable (σ θ) in
/-- The changes of triangle in the covering: they multiply the label on the right. -/
def coverChange (i : Fin 3) : Equiv.Perm (Φ × G) :=
  (σ i).prodShear fun x => Equiv.mulRight (θ i x)

/-- The group acts on the labels from the left. -/
instance : MulAction G (FlagSpace (coverChange σ θ)) where
  smul k := desc (fun p t => mk _ (p.1, k * p.2) t) fun i p t ht => by
    rw [← mk_apply (p.1, k * p.2) ht]
    exact congrArg (fun a => mk (coverChange σ θ) (σ i p.1, a) t) (mul_assoc _ _ _).symm
  one_smul e := by
    obtain ⟨p, t, rfl⟩ := exists_mk e
    exact congrArg (fun a => mk (coverChange σ θ) (p.1, a) t) (one_mul _)
  mul_smul k k' e := by
    obtain ⟨p, t, rfl⟩ := exists_mk e
    exact congrArg (fun a => mk (coverChange σ θ) (p.1, a) t) (mul_assoc _ _ _)

theorem smul_mk (k : G) (p : Φ × G) (t : stdSimplex ℝ (Fin 3)) :
    k • mk (coverChange σ θ) p t = mk _ (p.1, k * p.2) t :=
  rfl

/-- The changes of the covering commute with the action on the labels. -/
theorem apply_mul_of_mem_changes {t : Fin 3 → ℝ} {g : Equiv.Perm (Φ × G)}
    (hg : g ∈ changes (coverChange σ θ) t) (k : G) (p : Φ × G) :
    g (p.1, k * p.2) = ((g p).1, k * (g p).2) := by
  have h : changes (coverChange σ θ) t ≤
      Subgroup.centralizer {(Equiv.refl Φ).prodCongr (Equiv.mulLeft k)} := by
    rw [changes, Subgroup.closure_le]
    rintro _ ⟨i, -, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    ext p
    · rfl
    · exact mul_assoc k p.2 (θ i p.1)
  exact Equiv.congr_fun (Subgroup.mem_centralizer_singleton_iff.1 (h hg)) p

/-- A change of triangle lifts to the covering. -/
theorem exists_mem_changes {t : Fin 3 → ℝ} {g : Equiv.Perm Φ} (hg : g ∈ changes σ t) :
    ∃ g' ∈ changes (coverChange σ θ) t, ∀ p, (g' p).1 = g p.1 := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    exact ⟨_, Subgroup.subset_closure ⟨i, hi, rfl⟩, fun _ => rfl⟩
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨g', hg', hg⟩ := hg
    obtain ⟨h', hh', hh⟩ := hh
    exact ⟨g' * h', mul_mem hg' hh', fun p => (hg _).trans (congrArg g (hh p))⟩
  | inv g _ hg =>
    obtain ⟨g', hg', hg⟩ := hg
    exact ⟨g'⁻¹, inv_mem hg', fun p => Equiv.Perm.eq_inv_iff_eq.2 (by
      rw [← hg, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])⟩

/-- The projection of the covering. -/
def coverMap : FlagSpace (coverChange σ θ) → FlagSpace σ :=
  desc (fun p t => mk σ p.1 t) fun _ p _ ht => mk_apply p.1 ht

theorem coverMap_mk (p : Φ × G) (t : stdSimplex ℝ (Fin 3)) :
    coverMap (mk (coverChange σ θ) p t) = mk σ p.1 t :=
  rfl

theorem exists_mk_of_coverMap_eq {e : FlagSpace (coverChange σ θ)} {x : Φ}
    {t : stdSimplex ℝ (Fin 3)} (h : coverMap e = mk σ x t) : ∃ a, mk _ (x, a) t = e := by
  obtain ⟨p, s, rfl⟩ := exists_mk e
  obtain ⟨rfl, g, hg, rfl⟩ := mk_eq_mk.1 h
  obtain ⟨g', hg', h'⟩ := exists_mem_changes (θ := θ) hg
  exact ⟨(g' p).2, (mk_eq_mk.2 ⟨rfl, g', hg', show g' p = (g p.1, (g' p).2) from
    Prod.ext (h' p) rfl⟩).symm⟩

/-- The triangles with labels form a covering when the labels cancel around every corner. -/
theorem isQuotientCoveringMap
    (hθ : ∀ i, ∀ g ∈ changes (coverChange σ θ) (Pi.single i 1), ∀ x a b,
      g (x, a) = (x, b) → a = b) :
    IsQuotientCoveringMap (coverMap : FlagSpace (coverChange σ θ) → FlagSpace σ) G where
  toIsQuotientMap := by
    refine .of_comp
      (f := fun p : Σ _ : Φ, stdSimplex ℝ (Fin 3) => mk (coverChange σ θ) (p.1, 1) p.2)
      (continuous_sigma fun x => continuous_mk (x, 1)) (continuous_desc _ fun p => continuous_mk _)
      isQuotientMap_mk
  continuous_const_smul k := continuous_desc _ fun p => continuous_mk _
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro h
      obtain ⟨p, t, rfl⟩ := exists_mk e₂
      obtain ⟨a, rfl⟩ := exists_mk_of_coverMap_eq h
      exact ⟨a * p.2⁻¹, by simp [smul_mk]⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨p, t, rfl⟩ := exists_mk e₂
      rfl
  disjoint e := by
    obtain ⟨p, t, rfl⟩ := exists_mk e
    let A : Set (Φ × G) := {w | ∃ g ∈ changes (coverChange σ θ) t.1, g p = w}
    have hA : ∀ i, t.1 i = 0 → ∀ w, coverChange σ θ i w ∈ A ↔ w ∈ A := fun i hi w => by
      have hm : coverChange σ θ i ∈ changes (coverChange σ θ) t.1 :=
        Subgroup.subset_closure ⟨i, hi, rfl⟩
      exact ⟨fun ⟨g, hg, h⟩ => ⟨(coverChange σ θ i)⁻¹ * g, mul_mem (inv_mem hm) hg, by simp [h]⟩,
        fun ⟨g, hg, h⟩ => ⟨coverChange σ θ i * g, mul_mem hm hg, by simp [h]⟩⟩
    refine ⟨_, (isOpen_setOf_exists hA).mem_nhds ⟨p, ⟨1, one_mem _, rfl⟩, t, fun _ h => h, rfl⟩,
      fun k => ?_⟩
    rintro ⟨_, ⟨_, ⟨_, ⟨g, hg, rfl⟩, s, hs, rfl⟩, rfl⟩, _, ⟨g', hg', rfl⟩, s', -, h⟩
    obtain ⟨rfl, h', hh', he⟩ := mk_eq_mk.1 h
    obtain ⟨i, hi⟩ := exists_ne_zero t
    have hle : ∀ {u u' : Fin 3 → ℝ}, (∀ j, u' j ≠ 0 → u j ≠ 0) →
        changes (coverChange σ θ) u ≤ changes (coverChange σ θ) u' := fun h =>
      Subgroup.closure_mono (image_mono fun j hj => by_contra fun h' => h j h' hj)
    have h1 : ∀ j, (Pi.single i 1 : Fin 3 → ℝ) j ≠ 0 → t.1 j ≠ 0 := fun j hj => by
      obtain rfl : j = i := by_contra fun h => hj (Pi.single_eq_of_ne h _)
      exact hi
    have h2 : (g⁻¹ * h' * g') (p.1, p.2) = (p.1, k * p.2) := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq,
        apply_mul_of_mem_changes hg]
      exact he
    exact right_eq_mul.1 (hθ i _ (hle h1 (mul_mem (mul_mem (inv_mem hg) (hle hs hh')) hg'))
      _ _ _ h2)

/-- **Labels on a simply connected part of the glued space.** -/
theorem exists_label
    (hθ : ∀ i, ∀ g ∈ changes (coverChange σ θ) (Pi.single i 1), ∀ x a b,
      g (x, a) = (x, b) → a = b) {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {h : A → FlagSpace σ} (hh : IsEmbedding h) :
    ∃ l : Φ → G, ∀ x y, range (mk σ x) ⊆ range h → range (mk σ y) ⊆ range h → ∀ t,
      mk σ x t = mk σ y t → mk (coverChange σ θ) (x, l x) t = mk _ (y, l y) t := by
  have hc := (isQuotientCoveringMap hθ).isCoveringMap
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨e₀, he₀⟩ := (isQuotientCoveringMap hθ).surjective (h a₀)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := hc.existsUnique_continuousMap_lifts ⟨h, hh.continuous⟩ a₀ e₀ he₀
  have : PreconnectedSpace (stdSimplex ℝ (Fin 3)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 3)).isPreconnected
  -- the label of a triangle
  have key : ∀ x, ∃ a : G, range (mk σ x) ⊆ range h → ∀ b t, h b = mk σ x t →
      L b = mk (coverChange σ θ) (x, a) t := fun x => by
    by_cases hx : range (mk σ x) ⊆ range h
    · choose τ hτ using fun t => hx (mem_range_self t)
      have hτc : Continuous τ := hh.isInducing.continuous_iff.2 (by
        rw [show h ∘ τ = mk σ x from funext hτ]
        exact continuous_mk x)
      obtain ⟨t₀⟩ : Nonempty (stdSimplex ℝ (Fin 3)) := inferInstance
      have h1 : ∀ t, coverMap (L (τ t)) = mk σ x t := fun t => (congrFun hL (τ t)).trans (hτ t)
      obtain ⟨a, ha⟩ := exists_mk_of_coverMap_eq (h1 t₀)
      refine ⟨a, fun _ b t hb => ?_⟩
      obtain rfl : b = τ t := hh.injective (hb.trans (hτ t).symm)
      exact congrFun (hc.eq_of_comp_eq (L.continuous.comp hτc) (continuous_mk (x, a))
        (funext h1) t₀ ha.symm) t
    · exact ⟨1, fun h => absurd h hx⟩
  choose l hl using key
  refine ⟨l, fun x y hx hy t hxy => ?_⟩
  obtain ⟨b, hb⟩ := hx (mem_range_self t)
  exact (hl x hx b t hb).symm.trans (hl y hy b t (hb.trans hxy))

end FlagSpace

namespace CombinatorialMapB

open FlagSpace

variable {D V E F G : Type*} [Finite D] [Group G] {M : CombinatorialMapB D V E F} {c : D → G}

/-- The labels of the covering of a flat function: only the way along an edge changes them. -/
def edgeLabel (c : D → G) (i : Fin 3) (x : D × Bool) : G :=
  if i = 0 then c x.1 else 1

omit [Finite D] in
/-- Steps along a permutation multiply the values of a function. -/
theorem prodShear_pow_apply (φ : Equiv.Perm D) (c : D → G) (n : ℕ) (d : D) (a : G) :
    ((φ.prodShear fun d => Equiv.mulRight (c d) : Equiv.Perm (D × G)) ^ n) (d, a) =
      ((φ ^ n) d, a * ((List.range n).map fun k => c ((φ ^ k) d)).prod) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, List.range_succ, List.map_append, List.prod_append,
      ← mul_assoc, pow_succ' φ]
    simp

/-- The values of a flat function cancel around every corner. -/
theorem IsFlat.eq_of_mem_changes (hc : M.IsFlat c) (i : Fin 3) {g : Equiv.Perm ((D × Bool) × G)}
    (hg : g ∈ changes (coverChange M.flagChange (edgeLabel c)) (Pi.single i 1)) (x : D × Bool)
    {a b : G} (h : g (x, a) = (x, b)) : a = b := by
  fin_cases i
  · have h1 := apply_eq_of_mem_changes (f := Prod.snd) (fun j hj p => ?_) hg (x, a)
    · rw [h] at h1
      exact h1.symm
    · have hj : j ≠ 0 := fun h => by simp [h] at hj
      simp [coverChange, edgeLabel, hj]
  · have h1 := apply_eq_of_mem_changes (f := fun p : (D × Bool) × G =>
      s((p.1.1, p.2), (M.flip p.1.1, p.2 * c p.1.1))) (fun j hj p => ?_) hg (x, a)
    · rw [h] at h1
      obtain ⟨h1, -⟩ | ⟨h1, -⟩ := Sym2.eq_iff.1 h1
      · exact (Prod.ext_iff.1 h1).2.symm
      · exact absurd (Prod.ext_iff.1 h1).1.symm (M.flip_ne _)
    · obtain rfl | rfl : j = 0 ∨ j = 2 := by
        fin_cases j <;> simp at hj ⊢
      · rw [Sym2.eq_swap]
        simp [coverChange, edgeLabel, flagChange_zero, M.flip_flip, hc.1]
      · simp [coverChange, edgeLabel, flagChange_two]
  · let Ψ : Equiv.Perm (D × G) := (M.rot⁻¹ * M.flip).prodShear fun d => Equiv.mulRight (c d)
    have hΨ : ∀ d a, Ψ (d, a) = (M.rot.symm (M.flip d), a * c d) := fun _ _ => rfl
    let J : (D × Bool) × G → D × G := fun p => (if p.1.2 then p.1.1 else M.rot.symm p.1.1, p.2)
    have h1 := apply_eq_of_mem_changes
      (f := fun p => Quotient.mk (Equiv.Perm.SameCycle.setoid Ψ) (J p)) (fun j hj p => ?_) hg (x, a)
    · rw [h] at h1
      -- a walk round the face that comes back does not change the value
      have key : ∀ (n : ℕ) d a b, (Ψ ^ n) (d, a) = (d, b) → a = b := fun n d a b h => by
        rw [prodShear_pow_apply] at h
        obtain ⟨h2, h3⟩ := Prod.mk_inj.1 h
        rw [← h3, hc.2 d n h2, mul_one]
      obtain ⟨n | n, hn⟩ := Quotient.exact h1
      · exact (key n _ _ _ hn).symm
      · rw [zpow_negSucc, Equiv.Perm.inv_eq_iff_eq] at hn
        exact key _ _ _ _ hn.symm
    · obtain ⟨⟨d, s⟩, a⟩ := p
      obtain rfl | rfl : j = 0 ∨ j = 1 := by
        fin_cases j <;> simp at hj ⊢
      · cases s
        · refine Quotient.sound ⟨1, ?_⟩
          show Ψ (M.flip d, a * c d) = (M.rot.symm d, a)
          rw [hΨ, M.flip_flip, hc.1, mul_inv_cancel_right]
        · exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩)
      · cases s <;> simp [J, coverChange, edgeLabel, flagChange_one_true, flagChange_one_false]

/-- The point of a vertex does not depend on the triangle. -/
theorem mk_eq_mk_of_vert_eq {x y : D × Bool} (h : M.vert x.1 = M.vert y.1)
    {t : stdSimplex ℝ (Fin 3)} (h1 : t.1 1 = 0) (h2 : t.1 2 = 0) :
    FlagSpace.mk M.flagChange x t = FlagSpace.mk M.flagChange y t := by
  have hx : ∀ d s, FlagSpace.mk M.flagChange (d, s) t = FlagSpace.mk M.flagChange (d, true) t :=
    fun d s => by
      cases s
      · exact mk_apply (d, true) h2
      · rfl
  have key : ∀ (n : ℕ) d, FlagSpace.mk M.flagChange ((M.rot ^ n) d, true) t =
      FlagSpace.mk M.flagChange (d, true) t := by
    intro n
    induction n with
    | zero => exact fun d => rfl
    | succ n ih =>
      intro d
      rw [pow_succ, Equiv.Perm.mul_apply, ih, ← hx _ false]
      exact mk_apply (d, true) h1
  obtain ⟨n, -, hn⟩ := ((M.vert_eq_iff _ _).1 h).exists_pow_eq'
  rw [← Prod.mk.eta (p := x), ← Prod.mk.eta (p := y), hx, hx y.1, ← hn, key]

/-- **A flat function is trivial on the closed edge paths in an embedded disc.** The disc may be any
simply connected space that contains the closed faces in `S`, and the path runs along sides of
these faces. -/
theorem IsFlat.prod_eq_one_of_isEmbedding (hc : M.IsFlat c) {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {h : A → M.Realization}
    (hh : IsEmbedding h) {S : Set F} (hS : ∀ f ∈ S, M.closedFace f ⊆ range h) {γ : List D} {v : V}
    (hγ : M.IsPath γ v v) (hγS : ∀ d ∈ γ, M.face d ∈ S ∨ M.face (M.flip d) ∈ S) :
    (γ.map c).prod = 1 := by
  classical
  have hθ := fun i g hg x a b h => IsFlat.eq_of_mem_changes hc i (g := g) hg x (a := a) (b := b) h
  obtain ⟨l, hl⟩ := exists_label hθ hh
  have hin : ∀ x, M.flagFace x ∈ S → range (FlagSpace.mk M.flagChange x) ⊆ range h := fun x hx =>
    range_subset_iff.2 fun t => hS _ hx ⟨x, t, rfl, rfl⟩
  -- the point of the vertex and of the middle of the edge of a triangle
  let e : Fin 3 → stdSimplex ℝ (Fin 3) := fun i => ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
  have he : ∀ {i j : Fin 3}, j ≠ i → (e i).1 j = 0 := fun h => Pi.single_eq_of_ne h _
  -- the label belongs to the vertex
  have hvert : ∀ x y, M.flagFace x ∈ S → M.flagFace y ∈ S → M.vert x.1 = M.vert y.1 → l x = l y :=
    fun x y hx hy hxy => by
      obtain ⟨-, g, hg, h1⟩ := mk_eq_mk.1 (hl x y (hin x hx) (hin y hy) (e 0)
        (mk_eq_mk_of_vert_eq hxy (he (by decide)) (he (by decide))))
      have h2 := apply_eq_of_mem_changes (f := Prod.snd) (fun j hj p => ?_) hg (x, l x)
      · rw [h1] at h2
        exact h2.symm
      · have hj : j ≠ 0 := fun h => by simp [h, e] at hj
        simp [coverChange, edgeLabel, hj]
  obtain ⟨g, hg⟩ : ∃ g : V → G, ∀ x, M.flagFace x ∈ S → l x = g (M.vert x.1) := by
    refine ⟨fun v => if h : ∃ x, M.flagFace x ∈ S ∧ M.vert x.1 = v then l h.choose else 1,
      fun x hx => ?_⟩
    have h : ∃ y, M.flagFace y ∈ S ∧ M.vert y.1 = M.vert x.1 := ⟨x, hx, rfl⟩
    show l x = if h : ∃ y, M.flagFace y ∈ S ∧ M.vert y.1 = M.vert x.1 then l h.choose else 1
    rw [dif_pos h]
    exact hvert _ _ hx h.choose_spec.1 h.choose_spec.2.symm
  -- it changes along an edge by the value of the function
  have hedge : ∀ x, M.flagFace x ∈ S → c x.1 = (g (M.vert x.1))⁻¹ * g (M.vert (M.flip x.1)) :=
    fun x hx => by
      have hx' : M.flagFace (M.flagChange 0 x) ∈ S :=
        (flagFace_flagChange (i := 0) (by decide) x).symm ▸ hx
      have h1 := hl x _ (hin x hx) (hin _ hx') (e 1) (mk_apply x (he (by decide))).symm
      rw [← mk_apply (x, l x) (he (show (0 : Fin 3) ≠ 1 by decide))] at h1
      obtain ⟨-, g', hg', h2⟩ := mk_eq_mk.1 h1
      have h3 := hθ 1 g' hg' _ _ _ h2
      rw [hg x hx, hg _ hx'] at h3
      exact eq_inv_mul_of_mul_eq h3
  rw [hγ.prod_map_eq_of_potential (g := g) fun d hd => ?_, inv_mul_cancel]
  exact (hγS d hd).elim (hedge (d, true)) (hedge (d, false))

/-- **Closed edge paths in an embedded disc are null-homotopic**, if they run along the sides of
closed faces in the disc. -/
theorem isNullHomotopic_of_isEmbedding {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {h : A → M.Realization} (hh : IsEmbedding h) {S : Set F}
    (hS : ∀ f ∈ S, M.closedFace f ⊆ range h) {γ : List D} {v : V} (hγ : M.IsPath γ v v)
    (hγS : ∀ d ∈ γ, M.face d ∈ S ∨ M.face (M.flip d) ∈ S) : M.IsNullHomotopic γ :=
  LatticeConjectures.Surface.isNullHomotopic_of_forall_flat fun _ hc =>
    hc.prod_eq_one_of_isEmbedding hh hS hγ hγS

end CombinatorialMapB
