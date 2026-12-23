import Canon.Lemmas.FactorizationHomology.Properties.EmbGlue
import Canon.Lemmas.FactorizationHomology.Properties.FramingGraphUnion
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.FramingGraph

/-!
# Finite disjoint unions of pieces

Finitely many pieces embed as the parts of one framed manifold: the manifolds are placed at
different heights in one more coordinate of `ℝ^∞`, and a cube is the open part over the cube of
`ℝ^n` with its standard framing.

## Main results

* `FactorizationHomology.Emb1.isUnion_inclCubes`.
* `FactorizationHomology.exists_isUnion`: the union of finitely many pieces.
-/

universe v

open CategoryTheory Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace Emb1

/-- The cubes of a union of cubes, renamed, are its parts. -/
theorem isUnion_inclCubes {J : Type*} [Finite J] {k : J → ℕ} {N : ℕ}
    (e : (Σ i, Fin (k i)) ≃ Fin N) : IsUnion (inclCubes (n := n) e) where
  disjoint i i' hne := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', hp⟩
    exact hne (congrArg Sigma.fst (e.injective (congrArg Prod.fst hp))).symm
  exists_map_eq q := by
    obtain ⟨⟨i, a⟩, ha⟩ := e.surjective q.1
    exact ⟨i, (a, q.2), Prod.ext ha rfl⟩
  hasSmoothInverse i := by
    intro r U f g hU hf hg hr
    choose h hh using hr
    let V : Fin (k i) → Set (Fin n → ℝ) := fun a =>
      Subtype.val '' (g ⁻¹' ({e ⟨i, a⟩} ×ˢ Set.univ))
    have hV : ∀ a, IsOpen (V a) := fun a => hU.isOpenEmbedding_subtypeVal.isOpenMap _
      (((isOpen_discrete _).prod isOpen_univ).preimage
        (Piece.continuous_of_incl_eq hf.continuousOn hg))
    have hVU : ∀ a, V a ⊆ U := fun a y ⟨z, _, hz⟩ => hz ▸ z.2
    obtain ⟨N', Φ, hΦ, hΦv⟩ := exists_contDiffOn_glue V hV (fun a a' hne => by
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
        obtain rfl : z' = z := Subtype.ext hzz
        exact hne (eq_of_heq (Sigma.mk.inj (e.injective (hz.1.symm.trans hz'.1))).2))
      (fun _ => 1) (fun a y => ((fun _ => (a : ℝ)), (f y).2))
      fun a => contDiffOn_const.prodMk (hf.mono (hVU a)).snd
    have hmem : ∀ y : U, (y : Fin n → ℝ) ∈ V (h y).1 := fun y =>
      ⟨y, ⟨(congrArg Prod.fst (hh y)).symm, trivial⟩, rfl⟩
    refine ⟨h, N', Φ, hΦ.mono fun y hy => Set.mem_iUnion.2 ⟨_, hmem ⟨y, hy⟩⟩, fun y => ?_⟩
    obtain ⟨hΦ₁, hΦ₂⟩ := hΦv _ _ (hmem y)
    have hsnd : ((h y).2 : Fin n → ℝ) = (f y).2 := by
      have h1 := congrArg Prod.snd (hg y)
      rw [← hh y] at h1
      exact h1
    refine ⟨hh y, ?_, fun v w hw => ?_⟩
    · rw [hΦ₁, ← hsnd]
      rfl
    · obtain ⟨p, v', he⟩ := hw
      obtain rfl : w = v' := congrArg (fun g => g.2.2) he
      have hw2 : (fderiv ℝ f y v).2 = w := congrArg (fun g => g.2.1.2) he
      refine ⟨h y, w, ?_⟩
      have hd : HasFDerivAt (fun z => ((fun _ : Fin 1 => (((h y).1 : ℕ) : ℝ)), (f z).2))
          ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod
            ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y))) y.1 :=
        (hasFDerivAt_const _ y.1).prodMk
          (((hf.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt.snd)
      rw [hΦ₂, hd.fderiv]
      refine Prod.ext rfl (Prod.ext (congrArg (toInf 1 n) (Prod.ext rfl hw2)) ?_)
      change (((1 : GLn n))⁻¹ : GLn n).1 w = w
      rw [inv_one]
      rfl

/-- A union of parts glues to an embedding that makes its target the union of the images. -/
theorem IsUnion.isUnion_glue {ι : Type*} [Finite ι] {P : ι → Piece n} {Q R : Piece n}
    {e : ∀ i, Emb1 (P i) Q} (he : IsUnion e) {g : ∀ i, Emb1 (P i) R} (hg : IsUnion g) :
    IsUnion fun _ : Unit => he.glue g hg.disjoint where
  disjoint i i' h := (h (Subsingleton.elim i i')).elim
  exists_map_eq q := by
    have h : q ∈ Set.range (he.glue g hg.disjoint).map := by
      rw [he.range_glue g hg.disjoint]
      exact Set.mem_iUnion.2 (hg.exists_map_eq q)
    exact ⟨(), h⟩
  hasSmoothInverse _ := he.hasSmoothInverse_glue g hg.disjoint hg.hasSmoothInverse

end Emb1

/-- Finitely many framed manifolds are the parts of one framed manifold. -/
theorem exists_isUnion_manifold {ι : Type v} [Finite ι] (M : ι → FramedManifold n) :
    ∃ (U : FramedManifold n) (e : ∀ i, Emb1 (Sum.inr (M i) : Piece n) (Sum.inr U)),
      Emb1.IsUnion e := by
  classical
  cases nonempty_fintype ι
  choose r hM using fun i => (M i).isFramingGraph
  let R := Finset.univ.sup r
  have hR : ∀ i, r i ≤ R := fun i => Finset.le_sup (Finset.mem_univ i)
  let ht : ι → ℝ := fun i => ((Fintype.equivFin ι i : ℕ) : ℝ)
  have hht : ∀ i i', i ≠ i' → ∀ x : ℝ, |x - ht i| < 1 / 2 → |x - ht i'| < 1 / 2 → False := by
    intro i i' hne x hx hx'
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    obtain ⟨h3, h4⟩ := abs_lt.1 hx'
    refine hne ((Fintype.equivFin ι).injective (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.1 ?_)
      (Nat.lt_succ_iff.1 ?_))))
    · have h := (show ht i < ht i' + 1 by linarith)
      simp only [ht] at h
      exact_mod_cast h
    · have h := (show ht i' < ht i + 1 by linarith)
      simp only [ht] at h
      exact_mod_cast h
  let W : ι → Fin (R + 1) → ℝ := fun i => Pi.single (Fin.last R) (ht i)
  let w : ι → Inf n := fun i => toInf (R + 1) n (W i, 0)
  have hWlow : ∀ i (a : Fin (R + 1)), (a : ℕ) < r i → W i a = 0 := fun i a ha => by
    refine Pi.single_eq_of_ne (fun h => ?_) _
    subst h
    exact absurd ha (Nat.not_lt.2 (hR i))
  have hwR : ∀ i, (w i).1 R = ht i := fun i => by
    simp [w, toInf, HigherBord.extendZero, W, Fin.last]
  let G : ι → FrGraph n := fun i => (fun g => (g.1 + w i, g.2)) '' (M i).graph
  let O : ι → Set (Inf n) := fun i => {y | |y.1 R - ht i| < 1 / 2}
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (isOpen_lt ((((continuous_apply R).comp continuous_fst).sub continuous_const).abs)
      continuous_const)
  have hGin : ∀ i, IsFramingGraphIn (R + 1) (G i) := fun i =>
    IsFramingGraphIn.translate (hM i) ((hR i).trans (Nat.le_succ R)) (W i) (hWlow i)
  have hzero : ∀ i, ∀ y ∈ (M i).support, y.1 R = 0 := fun i y hy => by
    obtain ⟨u, v, hg⟩ := hy
    obtain ⟨S, φ, -, -, hS⟩ := hM i
    rw [hS] at hg
    obtain ⟨x, a, hx⟩ := hg
    rw [show y = toInf (r i) n x from congrArg Prod.fst hx]
    simp [toInf, HigherBord.extendZero, Nat.not_lt.2 (hR i)]
  have hmemO : ∀ i, ∀ y ∈ (M i).support, y + w i ∈ O i := fun i y hy => by
    change |(y + w i).1 R - ht i| < 1 / 2
    simp [hzero i y hy, hwR]
  have hU : IsFramingGraph (⋃ i, G i) := by
    refine (isFramingGraphIn_iUnion G hGin (fun i => toInf (R + 1) n ⁻¹' O i)
      (fun i => (hO i).preimage (continuous_toInf _ _)) (fun i i' hne => ?_)
      fun i g hg => ?_).isFramingGraph
    · exact Set.disjoint_left.2 fun y hy hy' => hht i i' hne _ hy hy'
    · obtain ⟨g, hgM, rfl⟩ := hg
      obtain ⟨S, φ, -, -, hS⟩ := hM i
      have hgS := hgM
      rw [hS] at hgS
      obtain ⟨x, a, rfl⟩ := hgS
      refine ⟨padCLM (r i) (R + 1) n x + (W i, 0), ?_, ?_⟩
      · change toInf (R + 1) n _ ∈ O i
        rw [toInf_map_add, toInf_padCLM ((hR i).trans (Nat.le_succ R))]
        exact hmemO i _ ⟨_, _, hgM⟩
      · rw [toInf_map_add, toInf_padCLM ((hR i).trans (Nat.le_succ R))]
  let U : FramedManifold n := ⟨⋃ i, G i, hU⟩
  have hGU : ∀ i y u v, (y, u, v) ∈ (M i).graph → (y + w i, u, v) ∈ U.graph :=
    fun i y u v h => Set.mem_iUnion.2 ⟨i, ⟨_, h, rfl⟩⟩
  have hUG : ∀ i y u v, (y, u, v) ∈ U.graph → y ∈ O i → (y - w i, u, v) ∈ (M i).graph := by
    intro i y u v h hy
    obtain ⟨j, ⟨y', u', v'⟩, hg, he⟩ := Set.mem_iUnion.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain rfl : j = i := by
      by_contra hne
      exact hht j i hne _ (hmemO j y' ⟨_, _, hg⟩) hy
    rwa [add_sub_cancel_right]
  let j : ∀ i, C((M i).support, U.support) := fun i =>
    ⟨fun p => ⟨(p : Inf n) + w i, let ⟨u, v, h⟩ := p.2; ⟨u, v, hGU i _ u v h⟩⟩,
      (continuous_subtype_val.add continuous_const).subtype_mk _⟩
  have hrange : ∀ i, Set.range (j i) = {q : U.support | (q : Inf n) ∈ O i} := fun i => Set.ext fun q =>
    ⟨fun ⟨p, hp⟩ => hp ▸ hmemO i p p.2, fun hq => by
      obtain ⟨u, v, h⟩ := q.2
      exact ⟨⟨q - w i, u, v, hUG i _ u v h hq⟩, Subtype.ext (sub_add_cancel _ _)⟩⟩
  have hemb : ∀ i, IsEmb1 (Sum.inr (M i)) (Sum.inr U) (j i) 1 := fun i => by
    refine ⟨⟨?_, ?_⟩, fun _ => rfl, fun s V f g hV hf hg => ?_⟩
    · exact IsEmbedding.of_comp (j i).continuous continuous_subtype_val
        ((Homeomorph.addRight (w i)).isEmbedding.comp IsEmbedding.subtypeVal)
    · rw [hrange i]
      exact (hO i).preimage continuous_subtype_val
    · let t := max s (R + 1)
      let c : (Fin t → ℝ) × (Fin n → ℝ) := padCLM (R + 1) t n (W i, 0)
      refine ⟨t, fun y => padCLM s t n (f y) + c,
        ((padCLM s t n).contDiff.comp_contDiffOn hf).add contDiffOn_const, fun y => ?_⟩
      have hval : ((j i) (g y) : Inf n) = toInf t n (padCLM s t n (f y) + c) := by
        rw [toInf_map_add, toInf_padCLM (le_max_left _ _), toInf_padCLM (le_max_right _ _), ← hg y]
        rfl
      refine ⟨hval, fun v a ha => ?_⟩
      have hd : HasFDerivAt (fun y => padCLM s t n (f y) + c)
          ((padCLM s t n).comp (fderiv ℝ f y)) y.1 := ((padCLM s t n).hasFDerivAt.comp y.1
        ((hf.contDiffAt (hV.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt).add_const c
      rw [hd.fderiv]
      change (Piece.incl (Sum.inr U) (j i (g y)), toInf t n (padCLM s t n _), a) ∈ U.graph
      rw [toInf_padCLM (le_max_left _ _)]
      exact hGU i _ _ _ ha
  refine ⟨U, fun i => ⟨(j i, 1), hemb i⟩, fun i i' hne => ?_, fun q => ?_, fun i => ?_⟩
  · change Disjoint (Set.range (j i)) (Set.range (j i'))
    rw [hrange, hrange]
    exact Set.disjoint_left.2 fun q hq hq' => hht i i' hne _ hq hq'
  · obtain ⟨u, v, h⟩ := q.2
    obtain ⟨i, ⟨y, u', v'⟩, hg, he⟩ := Set.mem_iUnion.1 h
    exact ⟨i, ⟨y, u', v', hg⟩, Subtype.ext (congrArg Prod.fst he)⟩
  · intro s V f g hV hf hg hr
    choose h hh using hr
    let t := max s (R + 1)
    let c : (Fin t → ℝ) × (Fin n → ℝ) := padCLM (R + 1) t n (W i, 0)
    refine ⟨h, t, fun y => padCLM s t n (f y) - c,
      ((padCLM s t n).contDiff.comp_contDiffOn hf).sub contDiffOn_const, fun y => ⟨hh y, ?_,
        fun v a ha => ?_⟩⟩
    · have h1 : toInf t n (padCLM s t n (f y) - c) + w i = toInf s n (f y) := by
        have h2 : w i = toInf t n c := (toInf_padCLM (le_max_right _ _) _).symm
        rw [h2, ← toInf_map_add, sub_add_cancel, toInf_padCLM (le_max_left _ _)]
      have h3 : (h y : Inf n) + w i = toInf s n (f y) :=
        (congrArg Subtype.val (hh y)).trans (hg y)
      exact add_right_cancel (h3.trans h1.symm)
    · have hd : HasFDerivAt (fun y => padCLM s t n (f y) - c)
          ((padCLM s t n).comp (fderiv ℝ f y)) y.1 := ((padCLM s t n).hasFDerivAt.comp y.1
        ((hf.contDiffAt (hV.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt).sub_const c
      rw [hd.fderiv]
      change (((h y : Inf n)), toInf t n (padCLM s t n _), ((1 : GLn n)⁻¹ : GLn n).1 a) ∈ (M i).graph
      rw [toInf_padCLM (le_max_left _ _), inv_one]
      have h4 : ((g y : U.support) : Inf n) = (h y : Inf n) + w i := by rw [← hh y]; rfl
      have h5 := hUG i _ _ _ ha ((hrange i).subset ⟨h y, hh y⟩)
      change (((g y : U.support) : Inf n) - w i, _, a) ∈ (M i).graph at h5
      rw [h4, add_sub_cancel_right] at h5
      exact h5

/-- The open part over the cube of `ℝ^n` with its standard framing. -/
def cubeManifold (n : ℕ) : FramedManifold n :=
  (FramedManifold.lin (1 : GLn n)).restrict {y | y.2 ∈ Cube n}
    ((RectMap.isOpen_cube n).preimage continuous_snd)

theorem mem_support_cubeManifold {y : Inf n} :
    y ∈ (cubeManifold n).support ↔ y.1 = 0 ∧ y.2 ∈ Cube n :=
  (FramedManifold.mem_support_restrict_iff _ _ _).trans
    (and_congr_left fun _ => FrGraph.mem_support_lin_iff)

/-- One cube is the open part over the cube of `ℝ^n` with its standard framing. -/
theorem exists_isUnion_cube (n : ℕ) :
    ∃ e : Emb1 (Sum.inl 1 : Piece n) (Sum.inr (cubeManifold n)),
      Emb1.IsUnion fun _ : Unit => e := by
  let j : C(Fin 1 × Cube n, (cubeManifold n).support) :=
    ⟨fun p => ⟨(0, p.2), mem_support_cubeManifold.2 ⟨rfl, p.2.2⟩⟩,
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hsurj : Function.Surjective j := fun q =>
    ⟨(0, ⟨q.1.2, (mem_support_cubeManifold.1 q.2).2⟩),
      Subtype.ext (Prod.ext (mem_support_cubeManifold.1 q.2).1.symm rfl)⟩
  have hz : ∀ v : Fin n → ℝ, toInf 0 n (0, v) = ((0 : ℕ → ℝ), v) := fun v =>
    Prod.ext (funext fun i => by simp [toInf, HigherBord.extendZero]) rfl
  have hj : IsEmb1 (Sum.inl 1) (Sum.inr (cubeManifold n)) j 1 := by
    refine isEmb1_inl_iff.2 ⟨⟨?_, ?_⟩, fun _ => rfl, fun c => ⟨0, fun x => (0, x),
      (contDiff_const.prodMk contDiff_id).contDiffOn, fun y => ⟨(hz _).symm, fun v => ?_⟩⟩⟩
    · refine IsEmbedding.of_comp j.continuous
        (g := fun q : (cubeManifold n).support => ((0 : Fin 1), q.1.2)) ?_
        (IsEmbedding.id.prodMap IsEmbedding.subtypeVal |> fun h => by
          convert h using 1
          funext p
          exact Prod.ext (Subsingleton.elim _ _) rfl)
      exact continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)
    · rw [hsurj.range_eq]
      exact isOpen_univ
    · have hd : HasFDerivAt (fun x : Fin n → ℝ => ((0 : Fin 0 → ℝ), x))
          ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ))) y.1 :=
        (hasFDerivAt_const _ y.1).prodMk (hasFDerivAt_id y.1)
      rw [hd.fderiv]
      change ((((0 : ℕ → ℝ)), (y : Fin n → ℝ)), toInf 0 n (0, v), v) ∈ (cubeManifold n).graph
      rw [hz]
      exact ⟨⟨rfl, rfl, rfl⟩, y.2⟩
  refine ⟨⟨(j, 1), hj⟩, ⟨fun i i' h => (h (Subsingleton.elim i i')).elim,
    fun q => ⟨(), hsurj q⟩, fun _ => ?_⟩⟩
  intro r U f g hU hf hg hr
  choose h hh using hr
  have hsnd : ∀ y, ((h y).2 : Fin n → ℝ) = (f y).2 := fun y =>
    (congrArg (fun q : (cubeManifold n).support => q.1.2) (hh y)).trans
      (congrArg Prod.snd (hg y))
  have h0 : ∀ y, (((h y).1 : Fin 1) : ℝ) = 0 := fun y => by
    rw [Fin.fin_one_eq_zero (h y).1]
    simp
  refine ⟨h, 1, fun y => (0, (f y).2), contDiffOn_const.prodMk hf.snd,
    fun y => ⟨hh y, ?_, fun v w hw => ⟨h y, w, ?_⟩⟩⟩
  · change toInf 1 n ((fun _ => (((h y).1 : Fin 1) : ℝ)), ((h y).2 : Fin n → ℝ)) = _
    rw [h0, hsnd]
    rfl
  · have hd : HasFDerivAt (fun z => ((0 : Fin 1 → ℝ), (f z).2))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y))) y.1 :=
      (hasFDerivAt_const _ y.1).prodMk
        (((hf.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt.snd)
    have hw2 : w = (fderiv ℝ f y v).2 := hw.1.2.2.trans rfl
    rw [hd.fderiv]
    refine Prod.ext rfl (Prod.ext (congrArg (toInf 1 n) (Prod.ext rfl hw2.symm)) ?_)
    change (((1 : GLn n))⁻¹ : GLn n).1 w = w
    rw [inv_one]
    rfl

/-- Every piece is, by an embedding with smooth inverse, a framed manifold. -/
theorem exists_isUnion_inr (P : Piece n) :
    ∃ (M : FramedManifold n) (e : Emb1 P (Sum.inr M)), Emb1.IsUnion fun _ : Unit => e := by
  rcases P with k | M
  · obtain ⟨c, hc⟩ := exists_isUnion_cube n
    obtain ⟨U, e, he⟩ := exists_isUnion_manifold fun _ : Fin k => cubeManifold n
    have hd := he.comp fun _ : Fin k => hc
    let eq : (Σ _ : Σ _ : Fin k, Unit, Fin 1) ≃ Fin k :=
      { toFun := fun z => z.1.1
        invFun := fun a => ⟨⟨a, ()⟩, 0⟩
        left_inv := fun z => by
          obtain ⟨⟨a, u⟩, b⟩ := z
          rw [Fin.fin_one_eq_zero b]
        right_inv := fun a => rfl }
    exact ⟨U, _, (Emb1.isUnion_inclCubes (n := n) eq).isUnion_glue hd⟩
  · exact ⟨M, Emb1.id _, fun i i' h => (h (Subsingleton.elim i i')).elim,
      fun q => ⟨(), q, rfl⟩, fun _ => Emb1.hasSmoothInverse_id _⟩

/-- Finitely many pieces are the parts of one framed manifold. -/
theorem exists_isUnion {ι : Type v} [Finite ι] (P : ι → Piece n) :
    ∃ (U : FramedManifold n) (e : ∀ i, Emb1 (P i) (Sum.inr U)), Emb1.IsUnion e := by
  choose M c hc using fun i => exists_isUnion_inr (P i)
  obtain ⟨U, e, he⟩ := exists_isUnion_manifold M
  have h := he.comp hc
  refine ⟨U, fun i => (e i).comp (c i), fun i i' hne => h.disjoint ⟨i, ()⟩ ⟨i', ()⟩ fun hii =>
    hne (congrArg Sigma.fst hii), fun q => ?_, fun i => h.hasSmoothInverse ⟨i, ()⟩⟩
  obtain ⟨⟨i, u⟩, p, hp⟩ := h.exists_map_eq q
  exact ⟨i, p, hp⟩

end FactorizationHomology
