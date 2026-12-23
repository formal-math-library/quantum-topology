/-
Shrinking disjoint unions of Euclidean spaces around finitely many points.
-/
import Canon.FactorizationHomology.Manifold
import Canon.HomologyTheories.Proofs.Line.Disks
import Canon.Lemmas.FactorizationHomology.DiskIsotopy
import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Shrinking disjoint unions of Euclidean spaces around finitely many points

A space `D` homeomorphic to `Fin m × ℝ^n` has `m` centres, one in each copy of `ℝ^n`, and for
every neighbourhood of the centres the identity of `D` is isotopic, through self embeddings
that fix the centres, to an embedding with image in this neighbourhood.  The finite unions of
disjoint open boxes in the copies of `ℝ^n` form a family of open subsets of `D` that is closed
under intersection, consists of disjoint unions of copies of `ℝ^n` and is a basis for the finite
subsets.

## Main results

* `HomologyTheories.exists_shrinking`: the isotopies.
* `HomologyTheories.exists_box_family`: the basis of boxes.
* `HomologyTheories.exists_disk_union_of_finite`: disks through finitely many points of a space
  covered by open copies of `ℝ^n`.
-/

universe u v

open Set Topology TopologicalSpace FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-! ### Shrinking -/

/-- An open neighbourhood of the origin of `ℝ^n` contains the image of the end of an isotopy of
the identity that fixes the origin. -/
theorem exists_euclideanShrinking {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ O) :
    ∃ F : unitInterval → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Continuous (fun p : unitInterval × EuclideanSpace ℝ (Fin n) => F p.1 p.2) ∧
        (∀ x, F 0 x = x) ∧ (∀ t, IsOpenEmbedding (F t)) ∧ (∀ t, F t 0 = 0) ∧ ∀ x, F 1 x ∈ O := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO 0 h0
  obtain ⟨F, hc, hF0, hFe, hF1⟩ := exists_continuous_shrink (0 : EuclideanSpace ℝ (Fin n))
    (half_pos hr)
  have hzero : Continuous fun t : unitInterval => F t 0 :=
    hc.comp (continuous_id.prodMk continuous_const)
  refine ⟨fun t x => F t x - F t 0, hc.sub (hzero.comp continuous_fst), fun x => by simp [hF0],
    fun t => ?_, fun t => sub_self _, fun x => hball ?_⟩
  · simp only [sub_eq_add_neg]
    exact (Homeomorph.addRight (-F t 0)).isOpenEmbedding.comp (hFe t)
  · have h₁ := hF1 x
    have h₂ := hF1 0
    rw [mem_ball_zero_iff] at h₁ h₂ ⊢
    exact (norm_sub_le _ _).trans_lt (by linarith)

variable {D : Type u} [TopologicalSpace D]

/-- A disjoint union of copies of `ℝ^n` has finitely many centres into whose neighbourhoods it
shrinks by isotopies of the identity that fix them. -/
theorem exists_shrinking {m : ℕ} (e : D ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :
    ∃ C : Set D, C.Finite ∧ ∀ W : Set D, IsOpen W → C ⊆ W →
      ∃ φ : C(unitInterval, Emb D D), φ 0 = Emb.id D ∧
        (∀ t, ∀ x ∈ C, φ t x = x) ∧ range (φ 1) ⊆ W := by
  refine ⟨range fun a => e.symm (a, 0), finite_range _, fun W hW hCW => ?_⟩
  choose F hFc hF0 hFe hFfix hF1 using fun a : Fin m =>
    exists_euclideanShrinking (hW.preimage (e.symm.continuous.comp (Continuous.prodMk_right a)))
      (hCW (mem_range_self a))
  let S : unitInterval × D → D := fun p => e.symm ((e p.2).1, F (e p.2).1 p.1 (e p.2).2)
  have hS : Continuous S := by
    have h : Continuous fun q : Fin m × (unitInterval × EuclideanSpace ℝ (Fin n)) =>
        F q.1 q.2.1 q.2.2 := continuous_prod_of_discrete_left.2 hFc
    have h' : Continuous fun p : unitInterval × D => F (e p.2).1 p.1 (e p.2).2 :=
      h.comp (f := fun p : unitInterval × D => ((e p.2).1, p.1, (e p.2).2)) (by fun_prop)
    exact e.symm.continuous.comp
      ((continuous_fst.comp (e.continuous.comp continuous_snd)).prodMk h')
  have hE : ∀ t, IsEmbedding fun x => S (t, x) := fun t => by
    have hE : IsEmbedding fun p : Fin m × EuclideanSpace ℝ (Fin n) =>
        (p.1, F p.1 t p.2) := by
      refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_prod_of_discrete_left.2 fun a =>
          (Continuous.prodMk_right a).comp (hFe a t).continuous) ?_ ?_).isEmbedding
      · rintro ⟨i, v⟩ ⟨j, w⟩ h
        obtain rfl : i = j := congrArg Prod.fst h
        exact Prod.ext rfl ((hFe i t).injective (congrArg Prod.snd h))
      · intro U hU
        have hsl : (fun p : Fin m × EuclideanSpace ℝ (Fin n) => (p.1, F p.1 t p.2)) '' U =
            ⋃ a, ({a} : Set (Fin m)) ×ˢ (F a t '' ((fun v => (a, v)) ⁻¹' U)) := by
          ext ⟨a, w⟩
          simp
        rw [hsl]
        exact isOpen_iUnion fun a => (isOpen_discrete _).prod
          ((hFe a t).isOpenMap _ (hU.preimage (Continuous.prodMk_right a)))
    exact e.symm.isEmbedding.comp (hE.comp e.isEmbedding)
  let Φ : C(unitInterval, C(D, D)) := (⟨S, hS⟩ : C(unitInterval × D, D)).curry
  refine ⟨⟨fun t => (⟨Φ t, hE t⟩ : Emb D D), continuous_induced_rng.2 Φ.continuous⟩,
    ?_, ?_, ?_⟩
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change S (0, x) = x
    simp [S, hF0]
  · rintro t _ ⟨a, rfl⟩
    change S (t, e.symm (a, 0)) = _
    simp [S, hFfix]
  · rintro _ ⟨x, rfl⟩
    exact hF1 (e x).1 (e x).2

/-! ### Boxes -/

/-- A non-empty open box in `ℝ^n` is homeomorphic to `ℝ^n`. -/
theorem nonempty_homeomorph_box {l r : Fin n → ℝ}
    (h : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (l i) (r i)}.Nonempty) :
    Nonempty ({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (l i) (r i)} ≃ₜ
      EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨x, hx⟩ := h
  let φ := fun i => (OpenArc.nonempty_homeomorph_of_isOpen_isConnected isOpen_Ioo
    (isConnected_Ioo ((hx i).1.trans (hx i).2))).some
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  refine ⟨{ toFun := fun y => e fun i => (φ i) ⟨y.1 i, y.2 i⟩
            invFun := fun y => ⟨e fun i => ((φ i).symm (y i) : ℝ),
              fun i => ((φ i).symm (y i)).2⟩
            left_inv := fun y => Subtype.ext (PiLp.ext fun i => ?_)
            right_inv := fun y => PiLp.ext fun i => ?_
            continuous_toFun := e.continuous.comp (by fun_prop)
            continuous_invFun := (e.continuous.comp (by fun_prop)).subtype_mk _ }⟩
  · exact congrArg Subtype.val ((φ i).symm_apply_apply _)
  · exact (φ i).apply_symm_apply _

/-- A point of an open subset of `ℝ^n` lies in an open box in it. -/
theorem exists_mem_box_subset {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) :
    ∃ l r : Fin n → ℝ, (∀ i, x i ∈ Ioo (l i) (r i)) ∧
      {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Ioo (l i) (r i)} ⊆ O := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (e.symm.isOpen_preimage.2 hO) (e x)
    (by simpa using hx)
  refine ⟨fun i => x i - ε, fun i => x i + ε, fun i => ⟨by linarith, by linarith⟩,
    fun y hy => ?_⟩
  have h : e y ∈ Metric.ball (e x) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    change dist (y i) (x i) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hy i).1, (hy i).2]
  simpa using hball h

/-- An open box is open. -/
theorem isOpen_box (l r : Fin n → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (l i) (r i)} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

variable {M : Type v} [TopologicalSpace M]

/-- A finite family of disjoint open subsets, each homeomorphic to `ℝ^n`, has a union
homeomorphic to a disjoint union of copies of `ℝ^n`. -/
theorem nonempty_homeomorph_sUnion {T : Set (Set M)} (hT : T.Finite)
    (hopen : ∀ b ∈ T, IsOpen b) (hdisj : T.PairwiseDisjoint id)
    (hb : ∀ b ∈ T, Nonempty (b ≃ₜ EuclideanSpace ℝ (Fin n))) :
    ∃ k : ℕ, Nonempty ((⋃₀ T : Set M) ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) := by
  have := hT.to_subtype
  refine exists_homeomorph_fin_prod_of_disjoint_cover
    (fun b : T => (Subtype.val ⁻¹' (b : Set M) : Set (⋃₀ T : Set M)))
    (fun b => (hopen b b.2).preimage continuous_subtype_val)
    (fun b c hbc => (hdisj b.2 c.2 (Subtype.coe_injective.ne hbc)).preimage _)
    (eq_univ_of_forall fun ⟨x, t, ht, hx⟩ => mem_iUnion.2 ⟨⟨t, ht⟩, hx⟩) fun b => ?_
  obtain ⟨ψ⟩ := hb b b.2
  let e : (Subtype.val ⁻¹' (b : Set M) : Set (⋃₀ T : Set M)) ≃ₜ (b : Set M) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, b.1, b.2, x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨1, ⟨(e.trans ψ).trans (Homeomorph.uniqueProd (Fin 1) _).symm⟩⟩

/-- A disjoint union of copies of `ℝ^n` has a family of open subsets that is closed under
intersection, consists of disjoint unions of copies of `ℝ^n` and is a basis for the finite
subsets. -/
theorem exists_box_family {m : ℕ} (e : D ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :
    ∃ B : Set (Opens D), (∀ V ∈ B, ∀ V' ∈ B, V ⊓ V' ∈ B) ∧
      (∀ V ∈ B, ∃ k : ℕ, Nonempty (V ≃ₜ Fin k × EuclideanSpace ℝ (Fin n))) ∧
      ∀ O : Set D, IsOpen O → ∀ P : Set D, P.Finite → P ⊆ O →
        ∃ V ∈ B, P ⊆ (V : Set D) ∧ (V : Set D) ⊆ O := by
  let φ : Fin m → EuclideanSpace ℝ (Fin n) → D := fun a v => e.symm (a, v)
  have hφ : ∀ a, IsOpenEmbedding (φ a) := fun a => by
    refine e.symm.isOpenEmbedding.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (Continuous.prodMk_right a) (Prod.mk_right_injective a) fun U hU => ?_)
    rw [← singleton_prod]
    exact (isOpen_discrete _).prod hU
  let IsBox : Set D → Prop := fun b => ∃ (a : Fin m) (l r : Fin n → ℝ),
    b = φ a '' {x | ∀ i, x i ∈ Ioo (l i) (r i)}
  have hopen : ∀ b, IsBox b → IsOpen b := by
    rintro _ ⟨a, l, r, rfl⟩
    exact (hφ a).isOpenMap _ (isOpen_box l r)
  have hinter : ∀ b b', IsBox b → IsBox b' → (b ∩ b').Nonempty → IsBox (b ∩ b') := by
    rintro _ _ ⟨a, l, r, rfl⟩ ⟨a', l', r', rfl⟩ ⟨x, ⟨y, -, rfl⟩, ⟨y', -, hy'⟩⟩
    obtain rfl : a' = a := congrArg Prod.fst (e.symm.injective hy')
    refine ⟨a', fun i => max (l i) (l' i), fun i => min (r i) (r' i), ?_⟩
    rw [← image_inter (hφ a').injective]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, max_lt_iff, lt_min_iff, ← forall_and]
    exact forall_congr' fun i => by tauto
  refine ⟨{V | ∃ T : Set (Set D), T.Finite ∧ (∀ b ∈ T, IsBox b ∧ b.Nonempty) ∧
    T.PairwiseDisjoint id ∧ (V : Set D) = ⋃₀ T}, ?_, ?_, ?_⟩
  · rintro V ⟨T, hT, hTb, hTd, hV⟩ V' ⟨T', hT', hTb', hTd', hV'⟩
    refine ⟨{c ∈ image2 (· ∩ ·) T T' | c.Nonempty}, (hT.image2 _ hT').subset (sep_subset _ _),
      ?_, ?_, ?_⟩
    · rintro _ ⟨⟨b, hb, b', hb', rfl⟩, hne⟩
      exact ⟨hinter b b' (hTb b hb).1 (hTb' b' hb').1 hne, hne⟩
    · rintro _ ⟨⟨b, hb, b', hb', rfl⟩, -⟩ _ ⟨⟨c, hc, c', hc', rfl⟩, -⟩ hne
      rcases eq_or_ne b c with rfl | h
      · exact (hTd' hb' hc' fun h' => hne (congrArg (b ∩ ·) h')).mono inter_subset_right
          inter_subset_right
      · exact (hTd hb hc h).mono inter_subset_left inter_subset_left
    · rw [Opens.coe_inf, hV, hV', sUnion_inter_sUnion]
      ext x
      simp only [mem_iUnion, mem_sUnion, mem_image2, exists_prop, Prod.exists, mem_prod,
        mem_inter_iff]
      constructor
      · rintro ⟨b, b', ⟨hb, hb'⟩, hxb, hxb'⟩
        exact ⟨b ∩ b', ⟨⟨b, hb, b', hb', rfl⟩, x, hxb, hxb'⟩, hxb, hxb'⟩
      · rintro ⟨_, ⟨⟨b, hb, b', hb', rfl⟩, -⟩, hxb, hxb'⟩
        exact ⟨b, b', ⟨hb, hb'⟩, hxb, hxb'⟩
  · rintro V ⟨T, hT, hTb, hTd, hV⟩
    obtain ⟨k, ⟨h⟩⟩ := nonempty_homeomorph_sUnion (n := n) hT (fun b hb => hopen b (hTb b hb).1)
      hTd fun b hb => by
      obtain ⟨⟨a, l, r, rfl⟩, hne⟩ := hTb b hb
      obtain ⟨ψ⟩ := nonempty_homeomorph_box (image_nonempty.1 hne)
      exact ⟨((hφ a).isEmbedding.homeomorphImage _).symm.trans ψ⟩
    exact ⟨k, ⟨(Homeomorph.setCongr hV).trans h⟩⟩
  · intro O hO P hP hPO
    have : T2Space D := e.symm.t2Space
    obtain ⟨W, hW, hWd⟩ := hP.t2_separation
    have hbox : ∀ p : P, ∃ b, IsBox b ∧ (p : D) ∈ b ∧ b ⊆ W p ∩ O := by
      rintro ⟨p, hp⟩
      obtain ⟨⟨a, y⟩, rfl⟩ := e.symm.surjective p
      obtain ⟨l, r, hy, hsub⟩ := exists_mem_box_subset
        (((hW _).2.inter hO).preimage (hφ a).continuous) (x := y) ⟨(hW _).1, hPO hp⟩
      exact ⟨_, ⟨a, l, r, rfl⟩, ⟨y, hy, rfl⟩, image_subset_iff.2 hsub⟩
    choose b hb hpb hbO using hbox
    have := hP.to_subtype
    refine ⟨⟨⋃₀ range b, isOpen_sUnion fun _ ⟨p, hp⟩ => hp ▸ hopen _ (hb p)⟩,
      ⟨range b, finite_range b, ?_, ?_, rfl⟩, fun p hp => ⟨_, ⟨⟨p, hp⟩, rfl⟩, hpb ⟨p, hp⟩⟩, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨hb p, p, hpb p⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ hne
      exact (hWd p.2 p'.2 fun h => hne (congrArg b (Subtype.ext h))).mono
        ((hbO p).trans inter_subset_left) ((hbO p').trans inter_subset_left)
    · rintro x ⟨_, ⟨p, rfl⟩, hx⟩
      exact (hbO p hx).2

/-- Finitely many points of an open subset, each of which lies in an open copy of `ℝ^n`, lie in
a disjoint union of copies of `ℝ^n` that is an open part of the subset. -/
theorem exists_disk_union_of_finite [T2Space M] {O : Set M} (hO : IsOpen O) {P : Set M}
    (hP : P.Finite) (hPO : P ⊆ O)
    (hchart : ∀ x ∈ P, ∃ g : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding g ∧ x ∈ range g) :
    ∃ (V : Opens M) (k : ℕ), Nonempty (V ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) ∧
      P ⊆ (V : Set M) ∧ (V : Set M) ⊆ O := by
  obtain ⟨W, hW, hWd⟩ := hP.t2_separation
  have hbox : ∀ p : P, ∃ b : Set M, IsOpen b ∧ Nonempty (b ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      (p : M) ∈ b ∧ b ⊆ W p ∩ O := by
    rintro ⟨p, hp⟩
    obtain ⟨g, hg, y, rfl⟩ := hchart p hp
    obtain ⟨l, r, hy, hsub⟩ := exists_mem_box_subset
      (((hW _).2.inter hO).preimage hg.continuous) (x := y) ⟨(hW _).1, hPO hp⟩
    obtain ⟨ψ⟩ := nonempty_homeomorph_box (l := l) (r := r) ⟨y, hy⟩
    exact ⟨_, hg.isOpenMap _ (isOpen_box l r),
      ⟨(hg.isEmbedding.homeomorphImage _).symm.trans ψ⟩, ⟨y, hy, rfl⟩, image_subset_iff.2 hsub⟩
  choose b hb hψ hpb hbO using hbox
  have := hP.to_subtype
  obtain ⟨k, ⟨h⟩⟩ := nonempty_homeomorph_sUnion (n := n) (finite_range b)
    (by rintro _ ⟨p, rfl⟩; exact hb p)
    (by rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ hne
        exact (hWd p.2 p'.2 fun h => hne (congrArg b (Subtype.ext h))).mono
          ((hbO p).trans inter_subset_left) ((hbO p').trans inter_subset_left))
    (by rintro _ ⟨p, rfl⟩; exact hψ p)
  refine ⟨⟨⋃₀ range b, isOpen_sUnion fun _ ⟨p, hp⟩ => hp ▸ hb p⟩, k, ⟨h⟩,
    fun p hp => ⟨_, ⟨⟨p, hp⟩, rfl⟩, hpb ⟨p, hp⟩⟩, ?_⟩
  rintro x ⟨_, ⟨p, rfl⟩, hx⟩
  exact (hbO p hx).2

end HomologyTheories

end
