/-
A band crossed without cancellation is an essential annulus.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.BundleRegion
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.NormalChords
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Crossings
import Canon.Manifold3.CharacteristicSubmanifold
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Normal bands are essential

The word of the core of a normal annulus that meets the middle discs is not trivial, and free
groups have no torsion, so the annulus is `π₁`-injective.  If it were parallel into `P`, a chord
of a crossing could be pushed into `P` with its ends fixed and its word would stay trivial, so in
a prime system its two ends would lie on one edge.

## Main results

* `SkeinStructure.Guts.DiscSystem.isEssentialAnnulus_of_normal`.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Paths that factor through a simply connected space with the same ends are homotopic. -/
private theorem homotopic_of_factor {S L : Type*} [TopologicalSpace S] [TopologicalSpace L]
    [SimplyConnectedSpace L] (k : C(L, S)) {x y : S} {p q : Path x y} {A B : L} (l l' : Path A B)
    (hp : ∀ t, p t = k (l t)) (hq : ∀ t, q t = k (l' t)) : p.Homotopic q := by
  obtain rfl : x = k A := by rw [← p.source, hp, l.source]
  obtain rfl : y = k B := by rw [← p.target, hp, l.target]
  rw [show p = l.map k.continuous from Path.ext (funext hp),
    show q = l'.map k.continuous from Path.ext (funext hq)]
  exact (SimplyConnectedSpace.paths_homotopic l l').map k

/-- The word between two parameters, of any path between them in a convex space of parameters. -/
private def wordBetween (D : DiscSystem P m) (j : C(ℝ × ℝ, X)) (A B : ℝ × ℝ) :
    FreeGroup (Fin m) :=
  D.word ((Path.segment A B).map j.continuous)

private theorem word_eq_wordBetween (j : C(ℝ × ℝ, X)) {A B : ℝ × ℝ} (l : Path A B) {x y : X}
    (p : Path x y) (hp : ∀ t, p t = j (l t)) : D.word p = wordBetween D j A B := by
  rw [word_congr (γ' := l.map j.continuous) hp]
  exact D.word_eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map j)

private theorem wordBetween_mul (j : C(ℝ × ℝ, X)) (A B C : ℝ × ℝ) :
    wordBetween D j A B * wordBetween D j B C = wordBetween D j A C := by
  rw [wordBetween, wordBetween, ← word_trans, ← Path.map_trans]
  exact word_eq_wordBetween j _ _ fun _ => rfl

/-- When one turn has a non-trivial word, the words of the turns from one point are different. -/
private theorem injective_wordBetween_turns (j : C(ℝ × ℝ, X)) {v : ℝ × ℝ}
    (hj : ∀ A : ℝ × ℝ, j (A + v) = j A) {A₀ : ℝ × ℝ} (h : wordBetween D j A₀ (A₀ + v) ≠ 1)
    (A : ℝ × ℝ) : Function.Injective fun n : ℤ => wordBetween D j A (A + n • v) := by
  have hper : ∀ (n : ℤ) (A : ℝ × ℝ), j (A + n • v) = j A := fun n A =>
    Function.Periodic.zsmul hj n A
  have hshift : ∀ (n : ℤ) (A B : ℝ × ℝ),
      wordBetween D j (A + n • v) (B + n • v) = wordBetween D j A B := fun n A B => by
    refine word_congr fun t => ?_
    show j (Path.segment (A + n • v) (B + n • v) t) = j (Path.segment A B t)
    rw [← hper n (Path.segment A B t)]
    congr 1
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_add, sub_smul, one_smul]
    abel
  have hadd : ∀ a b : ℤ, wordBetween D j A (A + (a + b) • v) =
      wordBetween D j A (A + a • v) * wordBetween D j A (A + b • v) := fun a b => by
    rw [← hshift a A (A + b • v), wordBetween_mul, add_assoc A, add_comm (b • v), ← add_zsmul]
  let φ : Multiplicative ℤ →* FreeGroup (Fin m) :=
    MonoidHom.mk' (fun a => wordBetween D j A (A + a.toAdd • v)) fun a b => hadd a.toAdd b.toAdd
  have hpow : ∀ n : ℤ, wordBetween D j A (A + n • v) = wordBetween D j A (A + v) ^ n := fun n => by
    have h : Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    have := (congrArg φ h).trans (map_zpow φ _ n)
    simpa [φ] using this
  have hconj : wordBetween D j A (A + v) =
      wordBetween D j A A₀ * wordBetween D j A₀ (A₀ + v) * (wordBetween D j A A₀)⁻¹ := by
    refine eq_mul_inv_iff_mul_eq.2 ?_
    have e := hshift 1 A A₀
    rw [one_zsmul] at e
    rw [wordBetween_mul]
    conv_lhs => rw [← e]
    exact wordBetween_mul j A (A + v) (A₀ + v)
  intro a b hab
  simp only [hpow] at hab
  have h1 : wordBetween D j A (A + v) ^ (a - b) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
  by_contra hne
  have h2 : wordBetween D j A (A + v) = 1 :=
    zpow_left_injective (sub_ne_zero.2 hne) (h1.trans (one_zpow _).symm)
  rw [hconj, conj_eq_one_iff] at h2
  exact h h2

/-- An embedded annulus with a turn of non-trivial word is `π₁`-injective. -/
private theorem isPi1Injective_of_word_ne_one (β : C(Circle × I, X)) (hβ : IsEmbedding β)
    {z : Circle} (δ : Path (β (z, 0)) (β (z, 0)))
    (hδ : ∀ t : I, δ t = β (z * Circle.exp (2 * π * (t : ℝ)), 0)) (h : D.word δ ≠ 1) :
    Manifold3.IsPi1Injective (range β) := by
  let k : C(ℝ × ℝ, range β) :=
    ⟨fun A => ⟨β (Circle.exp A.1, projIcc 0 1 zero_le_one A.2), mem_range_self _⟩, by fun_prop⟩
  let j : C(ℝ × ℝ, X) := ⟨fun A => (k A : X), continuous_subtype_val.comp k.continuous⟩
  have hkA : ∀ (n : ℤ) (A : ℝ × ℝ), k (A + n • ((2 * π, 0) : ℝ × ℝ)) = k A := fun n A => by
    refine Subtype.ext (congrArg β (Prod.ext (Circle.exp_eq_exp.2 ⟨n, ?_⟩) ?_))
    · simp [zsmul_eq_mul]
    · simp
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
  have hturn : wordBetween D j (θ, 0) ((θ, 0) + (2 * π, 0)) ≠ 1 := by
    rw [← word_eq_wordBetween j (Path.segment _ _) δ fun t => ?_]
    · exact h
    rw [hδ]
    show _ = β (Circle.exp _, projIcc 0 1 zero_le_one _)
    have e : (Path.segment ((θ, 0) : ℝ × ℝ) ((θ, 0) + (2 * π, 0)) t) =
        (θ + 2 * π * t, (0 : ℝ)) := by
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      ext <;> simp
      ring
    rw [e, Circle.exp_add, hθ]
    congr 2
    exact (projIcc_left _).symm
  let B : Circle × I ≃ₜ range β := hβ.toHomeomorph
  intro x a b hab
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      have hpq : (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val) :=
        Quotient.exact hab
      obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (B.symm x).1
      have hlift : ∀ p : Path x x, ∃ (n : ℤ) (l : Path ((a₀, ((B.symm x).2 : ℝ)) : ℝ × ℝ)
          ((a₀, ((B.symm x).2 : ℝ)) + n • ((2 * π, 0) : ℝ × ℝ))), ∀ t, p t = k (l t) := by
        intro p
        let g : C(ℝ, Circle) := ⟨fun t => (B.symm (p (projIcc 0 1 zero_le_one t))).1,
          continuous_fst.comp (B.symm.continuous.comp (p.continuous.comp continuous_projIcc))⟩
        obtain ⟨F, ⟨hF0, hF'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
          a₀ (by simp [g, ha₀])
        have hF : ∀ t : I, Circle.exp (F t) = (B.symm (p t)).1 := fun t =>
          (congrFun hF' t).trans (by simp [g, projIcc_val])
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (show Circle.exp (F 1) = Circle.exp (F 0) from
          (hF 1).trans (by simpa using (hF 0).symm))
        refine ⟨n, ⟨⟨fun t => (F t, ((B.symm (p t)).2 : ℝ)), ?_⟩, ?_, ?_⟩, fun t => ?_⟩
        · exact (F.continuous.comp continuous_subtype_val).prodMk
            (continuous_subtype_val.comp
              (continuous_snd.comp (B.symm.continuous.comp p.continuous)))
        · refine Prod.ext ?_ ?_
          · simpa using hF0
          · simp
        · refine Prod.ext ?_ ?_
          · simp [hn, hF0]
          · simp
        · refine B.symm.injective ?_
          show B.symm (p t) = B.symm (B (Circle.exp (F t), projIcc 0 1 zero_le_one _))
          rw [B.symm_apply_apply, hF]
          exact Prod.ext rfl (projIcc_val zero_le_one _).symm
      obtain ⟨n, l, hl⟩ := hlift p
      obtain ⟨n', l', hl'⟩ := hlift q
      obtain rfl : n = n' := by
        refine injective_wordBetween_turns (D := D) j
          (fun A => congrArg Subtype.val (by simpa using hkA 1 A)) hturn
          (a₀, ((B.symm x).2 : ℝ)) ?_
        show wordBetween D j _ _ = wordBetween D j _ _
        rw [← word_eq_wordBetween j l (p.map continuous_subtype_val) fun t =>
            congrArg Subtype.val (hl t),
          ← word_eq_wordBetween j l' (q.map continuous_subtype_val) fun t =>
            congrArg Subtype.val (hl' t)]
        exact D.word_eq_of_homotopic hpq
      exact Quotient.sound (homotopic_of_factor k l l' hl hl')

/-- A point of a side of a disc is joined in `P` to the middle without a letter. -/
private theorem exists_descent (i : Fin m) {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edges i) :
    ∃ γ : Path (D.side i true z) (D.slab i (z, 0)), (∀ t, γ t ∈ P) ∧ D.word γ = 1 := by
  let l : Path ((z, 1) : closedBall (0 : ℂ) 1 × ℝ) (z, 0) :=
    ⟨⟨fun t => (z, 1 - (t : ℝ)), by fun_prop⟩, by simp, by simp⟩
  refine ⟨(l.map (D.isOpenEmbedding_slab i).continuous).cast (by simp [side, height]) rfl,
    fun t => (D.slab_mem_iff i (z, 1 - (t : ℝ))).2 hz, ?_⟩
  show D.crossings.hol _ = 1
  rw [D.crossings.hol_eq_of_forall_mem (some i) _ fun t => mem_range_self _]
  simp [crossings, (D.isOpenEmbedding_slab i).injective.mem_set_image, side, height]

/-- **A band crossed by the middle discs without cancellation is essential.** -/
theorem isEssentialAnnulus_of_normal (hD : D.IsPrime) (c : (Circle × I) × ℝ → X)
    (hc : IsOpenEmbedding c)
    (hP : ∀ z, c ((z, 0), 0) ∈ P \ parabolic P ∧ c ((z, 1), 0) ∈ P \ parabolic P)
    (β : C(Circle × I, X)) (hβ : ∀ p, β p = c (p, 0)) (hn : IsNormalAnnulus D β)
    (hcross : ∃ z s, β (z, s) ∈ D.middle) :
    Manifold3.IsEssentialAnnulus P (range β) := by
  have hrange : range (fun p => c (p, 0)) = range β := congrArg range (funext fun p => (hβ p).symm)
  have hβe : IsEmbedding β := by
    rw [show ⇑β = c ∘ fun p => (p, (0 : ℝ)) from funext hβ]
    exact hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨η, ⟨K⟩⟩ := hn.exists_crossingData
  obtain ⟨z₀, s₀, hm⟩ := hcross
  let w : K.times := ⟨z₀, (K.mem_middle_iff (z₀, s₀)).1 hm⟩
  refine ⟨c, hc, hrange, hP, ?_, ?_⟩
  · -- the core has infinite order
    have hz : (w : Circle) * Circle.exp η ∉ K.times :=
      K.notMem_times w K.width_pos.ne' (abs_of_pos K.width_pos).le
    let δ : Path (β ((w : Circle) * Circle.exp η, 0)) (β ((w : Circle) * Circle.exp η, 0)) :=
      ⟨⟨fun t => β (w * Circle.exp η * Circle.exp (2 * π * (t : ℝ)), 0), by fun_prop⟩,
        by simp, by simp⟩
    refine isPi1Injective_of_word_ne_one (D := D) β hβe δ (fun t => rfl) fun h => ?_
    have hlen := K.word_length _ hz _ δ fun t => rfl
    rw [h, FreeGroup.toWord_one, List.length_nil] at hlen
    exact (Set.ncard_pos K.finite).2 ⟨w, w.2⟩ |>.ne hlen
  · -- a parallelism pushes the chord of the crossing into `P`
    rintro ⟨g, hg, hg0, hgside, hgtop⟩
    set i := K.disc w
    set q := K.chord w
    have hchord : ∀ s, g (((w : Circle), s), 0) = D.slab i (q s, 0) := fun s => by
      rw [hg0, ← hβ, K.slab_chord]
    have hedge : ∀ s : I, s = 0 ∨ s = 1 → q s ∈ D.edges i := fun s hs => by
      have := hgside ((w : Circle), s) 0 hs
      rw [hchord] at this
      exact (D.slab_mem_iff i (q s, 0)).1 this
    let G : C(I × I, X) := ⟨fun p => g (((w : Circle), p.1), p.2), hg.continuous.comp (by fun_prop)⟩
    let bot : Path (G (0, 0)) (G (1, 0)) := ⟨⟨fun t => G (t, 0), by fun_prop⟩, rfl, rfl⟩
    let top : Path (G (0, 1)) (G (1, 1)) := ⟨⟨fun t => G (t, 1), by fun_prop⟩, rfl, rfl⟩
    let left : Path (G (0, 0)) (G (0, 1)) := ⟨⟨fun t => G (0, t), by fun_prop⟩, rfl, rfl⟩
    let right : Path (G (1, 0)) (G (1, 1)) := ⟨⟨fun t => G (1, t), by fun_prop⟩, rfl, rfl⟩
    have hbot : D.word bot = 1 := by
      rw [word, D.crossings.hol_eq_of_forall_mem (some i) bot fun t => ⟨(q t, 0), (hchord t).symm⟩]
      show (D.crossings.g (some i) (g (((w : Circle), 0), 0)))⁻¹ *
        D.crossings.g (some i) (g (((w : Circle), 1), 0)) = 1
      rw [hchord, hchord]
      simp [crossings, (D.isOpenEmbedding_slab i).injective.mem_set_image]
    have hsquare := word_square (D := D) G bot top left right (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl
    rw [hbot, one_mul] at hsquare
    obtain ⟨γ₀, hγ₀, hw₀⟩ := exists_descent i (hedge 0 (Or.inl rfl))
    obtain ⟨γ₁, hγ₁, hw₁⟩ := exists_descent i (hedge 1 (Or.inr rfl))
    let γ : Path (D.side i true (q 0)) (D.side i true (q 1)) :=
      (γ₀.trans (((left.trans top).trans right.symm).cast (hchord 0).symm (hchord 1).symm)).trans
        γ₁.symm
    have hγP : range γ ⊆ P := by
      simp only [γ, Path.trans_range, Path.symm_range, Path.cast_coe, union_subset_iff,
        range_subset_iff]
      exact ⟨⟨hγ₀, ⟨fun t => hgside _ _ (Or.inl rfl), fun t => hgtop _⟩,
        fun t => hgside _ _ (Or.inr rfl)⟩, hγ₁⟩
    have hγw : D.word γ = 1 := by
      simp only [γ, word_trans, word_symm, hw₀, hw₁, one_mul, inv_one, mul_one]
      have hcast : D.word (((left.trans top).trans right.symm).cast (hchord 0).symm
          (hchord 1).symm) = D.word ((left.trans top).trans right.symm) := word_congr fun _ => rfl
      rw [hcast, word_trans, word_trans, word_symm, ← hsquare, mul_inv_cancel]
    exact K.notMem_component w (hD.edge_eq i true _ (hedge 0 (Or.inl rfl)) _ (hedge 1 (Or.inr rfl))
      (hD.face_eq_of_word_eq_one (side_mem true (hedge 0 (Or.inl rfl))).2
        (side_mem true (hedge 1 (Or.inr rfl))).2 γ (fun t => hγP (mem_range_self t)) hγw))

end SkeinStructure.Guts.DiscSystem

end
