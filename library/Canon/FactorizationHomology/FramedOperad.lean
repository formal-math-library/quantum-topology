import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StdSimplex
import Canon.FactorizationHomology.FramedPiece
import Canon.Lemmas.FactorizationHomology.FramedManifold
import Canon.Lemmas.FactorizationHomology.FramingGraph
import Canon.InfinityCat.FinPointed
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.Finitary

/-!
# Framed manifolds with little cubes

The topological coloured operad of framed manifolds, a piece being a disjoint union of standard
open cubes or a framed manifold in some `ℝ^r × ℝ^n`, through its topological category of
operators, and its operadic nerve.  The operations from `P₁, …, P_k` to `Q` are the `k`-tuples of
framed embeddings of the `P_i` in `Q` with pairwise disjoint images.

## Main definitions

* `FactorizationHomology.Piece.incl`, `FactorizationHomology.Piece.graph`: a piece as a framed
  manifold in `ℝ^∞ × ℝ^n`.
* `FactorizationHomology.Emb1 P Q`: the space of framed embeddings of the piece `P` in the piece
  `Q` (`IsEmb1`): smooth open embeddings with a homotopy from the framing of `P` to the framing
  pulled back from `Q`; `Emb1.id`, `Emb1.comp`, `Emb1.ofRect` and `Emb1.incl`.
* `FactorizationHomology.FrFam n`: the category of operators.  Its objects are the finite
  families of pieces; a morphism sends each member of the source family to the base point or
  embeds it in a member of the target family, and the members embedded in the same member have
  disjoint images.
* `FactorizationHomology.FrOp n`: the operadic nerve, the homotopy coherent nerve of this
  topological category.
* `FactorizationHomology.FrOp.proj n`: its map to the nerve of pointed finite sets.
* `FactorizationHomology.FrOp.ofNerve n`: the map from the nerve of the category of families.
* `FactorizationHomology.CubeUnions n`: the disjoint unions of cubes and their rectilinear
  embeddings, inside the part of `FrOp n` over the pointed set `⟨1⟩`.
-/

universe w

open CategoryTheory Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

namespace Piece

/-- The points of a piece in `ℝ^∞ × ℝ^n`: a point `x` of the cube with the number `c` lies at
`((c, 0, 0, …), x)`, and a point of a framed manifold at itself. -/
def incl : ∀ P : Piece n, P.pts → Inf n
  | Sum.inl _, p => toInf 1 n (fun _ => (p.1 : ℝ), (p.2 : Fin n → ℝ))
  | Sum.inr _, p => Subtype.val p

/-- The framing graph of a piece: for a union of cubes that of the standard framing, in which a
horizontal tangent vector is its own vector of coordinates. -/
def graph : Piece n → FrGraph n
  | Sum.inl k =>
      {g | ∃ (p : Fin k × Cube n) (v : Fin n → ℝ),
        g = (incl (Sum.inl k) p, toInf 1 n (0, v), v)}
  | Sum.inr M => M.graph

theorem incl_injective : ∀ P : Piece n, Function.Injective P.incl
  | Sum.inl k => fun p q h => by
      have h0 := congrFun (congrArg Prod.fst h) 0
      simp only [incl, toInf, HigherBord.extendZero, Nat.lt_one_iff, dite_true, Nat.cast_inj] at h0
      exact Prod.ext (Fin.ext h0) (Subtype.ext (congrArg Prod.snd h :))
  | Sum.inr _ => Subtype.val_injective

instance instLocallyCompactSpace : ∀ P : Piece n, LocallyCompactSpace P.pts
  | Sum.inl k => inferInstanceAs (LocallyCompactSpace (Fin k × Cube n))
  | Sum.inr M => inferInstanceAs (LocallyCompactSpace M.support)

end Piece

/-- A pair `(j, γ)` is a *framed embedding* of the piece `P` in the piece `Q`: `j` is an open
embedding, `γ` is a family of paths of invertible matrices that start at the identity, and `j`
is smooth and pulls the framing of `Q` back to the end of the paths.  In detail, for every
smooth map `f` from an open subset `U` of `ℝ^n` to `P` the composite `f'` of `f` with `j` is
smooth, and if the differential of `f` at `y` sends `v` to a tangent vector with the
coordinates `w`, then that of `f'` sends `v` to a tangent vector with the coordinates
`γ (g y, 1) w`, where `g` is the map `f` seen as a map to the points of `P`.  So `γ` is a
homotopy from the framing of `P` to the framing pulled back along `j`. -/
def IsEmb1 (P Q : Piece n) (j : C(P.pts, Q.pts)) (γ : C(P.pts × I, GLn n)) : Prop :=
  IsOpenEmbedding j ∧ (∀ p, γ (p, 0) = 1) ∧
    ∀ (r : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (g : U → P.pts),
      IsOpen U → ContDiffOn ℝ ∞ f U → (∀ y, P.incl (g y) = toInf r n (f y)) →
        ∃ (s : ℕ) (f' : (Fin n → ℝ) → (Fin s → ℝ) × (Fin n → ℝ)), ContDiffOn ℝ ∞ f' U ∧
          ∀ y : U, Q.incl (j (g y)) = toInf s n (f' y) ∧
            ∀ v w : Fin n → ℝ, (P.incl (g y), toInf r n (fderiv ℝ f y v), w) ∈ P.graph →
              (Q.incl (j (g y)), toInf s n (fderiv ℝ f' y v),
                (γ (g y, 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w) ∈ Q.graph

theorem isEmb1_id (P : Piece n) : IsEmb1 P P (ContinuousMap.id _) 1 :=
  ⟨IsOpenEmbedding.id, fun _ => rfl, fun r _ f _ _ hf hg =>
    ⟨r, f, hf, fun y => ⟨hg y, fun _ _ h => h⟩⟩⟩

theorem IsEmb1.comp {P Q R : Piece n} {j : C(P.pts, Q.pts)} {γ : C(P.pts × I, GLn n)}
    {j' : C(Q.pts, R.pts)} {γ' : C(Q.pts × I, GLn n)} (h : IsEmb1 P Q j γ)
    (h' : IsEmb1 Q R j' γ') :
    IsEmb1 P R (j'.comp j) ((γ'.comp (j.prodMap (ContinuousMap.id I))) * γ) := by
  refine ⟨h'.1.comp h.1, fun p => ?_, fun r U f g hU hf hg => ?_⟩
  · change γ' (j p, 0) * γ (p, 0) = 1
    rw [h'.2.1, h.2.1, one_mul]
  · obtain ⟨s, f', hf', hg'⟩ := h.2.2 r U f g hU hf hg
    obtain ⟨t, f'', hf'', hg''⟩ := h'.2.2 s U f' (fun y => j (g y)) hU hf' fun y => (hg' y).1
    exact ⟨t, f'', hf'', fun y =>
      ⟨(hg'' y).1, fun v w hw => (hg'' y).2 v _ ((hg' y).2 v w hw)⟩⟩

/-- The inclusion of `ℝ^r × ℝ^n` in `ℝ^s × ℝ^n` that extends by zero, or truncates if
`s < r`. -/
def padCLM (r s n : ℕ) : ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin s → ℝ) × (Fin n → ℝ)) :=
  (ContinuousLinearMap.pi fun i : Fin s =>
    if h : (i : ℕ) < r then ContinuousLinearMap.proj ⟨i, h⟩ else 0).prodMap
      (ContinuousLinearMap.id ℝ _)

theorem toInf_padCLM {r s : ℕ} (h : r ≤ s) (p : (Fin r → ℝ) × (Fin n → ℝ)) :
    toInf s n (padCLM r s n p) = toInf r n p := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i < r
  · simp [toInf, HigherBord.extendZero, padCLM, hi, hi.trans_le h]
  · by_cases hs : i < s <;> simp [toInf, HigherBord.extendZero, padCLM, hi, hs]

/-- A pair `(j, γ)` is a framed embedding of `k` cubes in a piece exactly when `j` is an open
embedding, the paths start at the identity and `j` has on each cube a smooth chart whose
differential sends `v` to a tangent vector with the coordinates `γ (x, 1) v`. -/
theorem isEmb1_inl_iff {k : ℕ} {Q : Piece n} {j : C(Piece.pts (Sum.inl k : Piece n), Q.pts)}
    {γ : C(Piece.pts (Sum.inl k : Piece n) × I, GLn n)} :
    IsEmb1 (Sum.inl k) Q j γ ↔ IsOpenEmbedding j ∧ (∀ p, γ (p, 0) = 1) ∧ ∀ c : Fin k,
      ∃ (r : ℕ) (f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)), ContDiffOn ℝ ∞ f (Cube n) ∧
        ∀ y : Cube n, Q.incl (j (c, y)) = toInf r n (f y) ∧
          ∀ v : Fin n → ℝ, (Q.incl (j (c, y)), toInf r n (fderiv ℝ f y v),
            (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) ∈ Q.graph := by
  constructor
  · rintro ⟨ho, h0, h⟩
    refine ⟨ho, h0, fun c => ?_⟩
    obtain ⟨s, f', hf', hg⟩ := h 1 (Cube n) (fun y => ((fun _ => (c : ℝ)), y)) (fun y => (c, y))
      (RectMap.isOpen_cube n) (contDiff_const.prodMk contDiff_id).contDiffOn fun _ => rfl
    refine ⟨s, f', hf', fun y => ⟨(hg y).1, fun v => (hg y).2 v v ⟨(c, y), v, ?_⟩⟩⟩
    have hd : HasFDerivAt (fun y : Fin n → ℝ => ((fun _ : Fin 1 => (c : ℝ)), y))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ))) y.1 :=
      (hasFDerivAt_const _ y.1).prodMk (hasFDerivAt_id y.1)
    rw [hd.fderiv]
    rfl
  · rintro ⟨ho, h0, h⟩
    refine ⟨ho, h0, fun r U f g hU hf hg => ?_⟩
    choose s F hF hG using h
    classical
    obtain ⟨N, hN⟩ : ∃ N, ∀ c, s c ≤ N :=
      ⟨Finset.univ.sup s, fun c => Finset.le_sup (Finset.mem_univ c)⟩
    let f' : (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) := fun y =>
      if hy : y ∈ U then padCLM (s (g ⟨y, hy⟩).1) N n (F (g ⟨y, hy⟩).1 (f y).2) else 0
    have hsnd : ∀ y : U, (f y).2 = ((g y).2 : Fin n → ℝ) := fun y =>
      (congrArg Prod.snd (hg y)).symm
    have key : ∀ y₀ : U, f' =ᶠ[𝓝 y₀.1]
        fun y => padCLM (s (g y₀).1) N n (F (g y₀).1 (f y).2) := by
      intro y₀
      have hU₀ := hU.mem_nhds y₀.2
      have he : ContinuousAt (fun y => (toInf r n (f y)).1 0) y₀.1 :=
        ((continuous_apply 0).comp (continuous_fst.comp (continuous_toInf r n))).continuousAt.comp
          ((hf.continuousOn).continuousAt hU₀)
      have hc : ∀ y : U, (toInf r n (f y)).1 0 = ((g y).1 : ℝ) := fun y => by
        rw [← hg y]
        simp [Piece.incl, toInf, HigherBord.extendZero]
      filter_upwards [hU₀, he.eventually (Metric.ball_mem_nhds _ one_pos)] with y hy hball
      have hlt : |((g ⟨y, hy⟩).1 : ℝ) - ((g y₀).1 : ℝ)| < 1 := by
        rw [← hc, ← hc, ← Real.dist_eq]
        exact hball
      have heq : (g ⟨y, hy⟩).1 = (g y₀).1 := by
        obtain ⟨h1, h2⟩ := abs_lt.1 hlt
        refine Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.1 ?_) (Nat.lt_succ_iff.1 ?_))
        · exact_mod_cast (show (((g ⟨y, hy⟩).1 : ℕ) : ℝ) < ((g y₀).1 : ℕ) + 1 by linarith)
        · exact_mod_cast (show (((g y₀).1 : ℕ) : ℝ) < ((g ⟨y, hy⟩).1 : ℕ) + 1 by linarith)
      simp only [f', dif_pos hy]
      exact congrArg (fun c => padCLM (s c) N n (F c (f y).2)) heq
    have hFat : ∀ y : U, ContDiffAt ℝ ∞ (F (g y).1) (f y).2 := fun y =>
      (hF _).contDiffAt ((RectMap.isOpen_cube n).mem_nhds (by rw [hsnd]; exact (g y).2.2))
    refine ⟨N, f', fun y hy => ((((padCLM _ N n).contDiff.contDiffAt).comp y
      ((hFat ⟨y, hy⟩).comp y (hf.contDiffAt (hU.mem_nhds hy)).snd)).congr_of_eventuallyEq
        (key ⟨y, hy⟩)).contDiffWithinAt, fun y => ?_⟩
    have hval : f' y = padCLM (s (g y).1) N n (F (g y).1 (f y).2) := (key y).eq_of_nhds
    refine ⟨?_, fun v w hw => ?_⟩
    · rw [hval, toInf_padCLM (hN _), hsnd]
      exact (hG (g y).1 (g y).2).1
    · have hdf : HasFDerivAt f (fderiv ℝ f y) y.1 :=
        ((hf.contDiffAt (hU.mem_nhds y.2)).differentiableAt (by simp)).hasFDerivAt
      have hdF : HasFDerivAt (F (g y).1) (fderiv ℝ (F (g y).1) (f y).2) (f y).2 :=
        ((hFat y).differentiableAt (by simp)).hasFDerivAt
      have hd := (((padCLM (s (g y).1) N n).hasFDerivAt).comp y.1
        (hdF.comp y.1 hdf.snd)).congr_of_eventuallyEq (key y)
      obtain ⟨p, v', he⟩ := hw
      obtain rfl : w = v' := congrArg (fun g => g.2.2) he
      have h2 : (fderiv ℝ f y v).2 = w := congrArg (fun g => g.2.1.2) he
      rw [hd.fderiv]
      change (Q.incl (j (g y)), toInf N n (padCLM _ N n
        (fderiv ℝ (F (g y).1) (f y).2 (fderiv ℝ f y v).2)), _) ∈ Q.graph
      rw [toInf_padCLM (hN _), hsnd, h2]
      exact (hG (g y).1 (g y).2).2 w

/-- A rectilinear embedding of cubes in cubes is, on each cube, a rectilinear embedding of the
cube in one of the cubes. -/
theorem IsRectilinear.exists_rectMap {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    (h : IsRectilinear j) (c : Fin k) :
    ∃ (c' : Fin l) (ρ : RectMap n), ∀ y : Cube n, j (c, y) = (c', ρ.apply y) := by
  obtain ⟨c', a, b, ha, hj⟩ := h.2 c
  refine ⟨c', RectMap.ofBounds a b ha fun y i => ?_, fun y =>
    Prod.ext (hj y).1 (Subtype.ext (funext fun i => (hj y).2 i))⟩
  rw [← (hj y).2 i]
  exact (j (c, y)).2.2 i

/-- An injective map of cubes to cubes that on each cube is a rectilinear embedding of the cube
in one of the cubes is a rectilinear embedding. -/
theorem isRectilinear_of_injective {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    (hj : Function.Injective j)
    (h : ∀ c : Fin k, ∃ (c' : Fin l) (ρ : RectMap n), ∀ y : Cube n, j (c, y) = (c', ρ.apply y)) :
    IsRectilinear j := by
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous hj
    (isOpenMap_prod_of_discrete_left.2 fun c => ?_), fun c => ?_⟩
  · obtain ⟨c', ρ, hρ⟩ := h c
    have : (fun y : Cube n => j (c, y)) = (fun z : Cube n => (c', z)) ∘ ρ.apply :=
      funext fun y => hρ y
    rw [this]
    exact (isOpenMap_prod_of_discrete_left.1 (IsOpenMap.id (X := Fin l × Cube n)) c').comp
      ρ.isOpenEmbedding_apply.isOpenMap
  · obtain ⟨c', ρ, hρ⟩ := h c
    refine ⟨c', ρ.scale, ρ.shift, ρ.scale_pos, fun y => ?_⟩
    rw [hρ y]
    exact ⟨rfl, fun _ => rfl⟩

/-- The family `γ` of paths of invertible matrices is *the path of the rectilinear embedding*
`j`: on each cube, where `j` is a rectilinear embedding `ρ` of the cube, it is the path
`t ↦ ρ.twist t` of the diagonal matrices with the entries `aᵢ ^ t`, from the identity to the
differential of `ρ`.  It records the homotopy from the standard framing of the cubes to the
framing pulled back along `j`. -/
def IsRectPath {k l : ℕ} (j : C(Fin k × Cube n, Fin l × Cube n))
    (γ : C((Fin k × Cube n) × I, GLn n)) : Prop :=
  ∀ (c : Fin k) (c' : Fin l) (ρ : RectMap n), (∀ y : Cube n, j (c, y) = (c', ρ.apply y)) →
    ∀ (y : Cube n) (t : I), γ ((c, y), t) = ρ.twist t

/-- A pair `(j, γ)` of a rectilinear embedding `j` of `k` cubes in `l` cubes and its path `γ`
of diagonal matrices, which is determined by `j`. -/
def IsRectPair {k l : ℕ} (j : C(Fin k × Cube n, Fin l × Cube n))
    (γ : C((Fin k × Cube n) × I, GLn n)) : Prop :=
  IsRectilinear j ∧ IsRectPath j γ

theorem isRectPair_iff {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    {γ : C((Fin k × Cube n) × I, GLn n)} :
    IsRectPair j γ ↔ Function.Injective j ∧ ∀ c : Fin k, ∃ (c' : Fin l) (ρ : RectMap n),
      ∀ y : Cube n, j (c, y) = (c', ρ.apply y) ∧ ∀ t : I, γ ((c, y), t) = ρ.twist t := by
  constructor
  · intro h
    refine ⟨h.1.1.injective, fun c => ?_⟩
    obtain ⟨c', ρ, hρ⟩ := h.1.exists_rectMap c
    exact ⟨c', ρ, fun y => ⟨hρ y, fun t => h.2 c c' ρ hρ y t⟩⟩
  · intro h
    refine ⟨isRectilinear_of_injective h.1 fun c => ?_, fun c c' ρ hρ y t => ?_⟩
    · obtain ⟨c', ρ, hρ⟩ := h.2 c
      exact ⟨c', ρ, fun y => (hρ y).1⟩
    · obtain ⟨c'', ρ', hρ'⟩ := h.2 c
      have : ρ = ρ' := RectMap.eq_of_apply_eq fun x =>
        congrArg Prod.snd ((hρ x).symm.trans (hρ' x).1)
      rw [(hρ' y).2 t, this]

theorem IsRectPair.comp {k l m : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    {γ : C((Fin k × Cube n) × I, GLn n)} {j' : C(Fin l × Cube n, Fin m × Cube n)}
    {γ' : C((Fin l × Cube n) × I, GLn n)} (h : IsRectPair j γ) (h' : IsRectPair j' γ') :
    IsRectPair (j'.comp j) ((γ'.comp (j.prodMap (ContinuousMap.id I))) * γ) := by
  rw [isRectPair_iff] at h h' ⊢
  refine ⟨h'.1.comp h.1, fun c => ?_⟩
  obtain ⟨c', ρ, hρ⟩ := h.2 c
  obtain ⟨c'', ρ', hρ'⟩ := h'.2 c'
  refine ⟨c'', ρ'.comp ρ, fun y => ⟨?_, fun t => ?_⟩⟩
  · change j' (j (c, y)) = _
    rw [(hρ y).1, (hρ' _).1, RectMap.apply_comp]
  · change γ' (j (c, y), t) * γ ((c, y), t) = _
    rw [(hρ y).1, (hρ y).2, (hρ' _).2, RectMap.twist_comp]

theorem IsRectPair.id (k : ℕ) :
    IsRectPair (ContinuousMap.id (Fin k × Cube n)) 1 :=
  isRectPair_iff.2 ⟨Function.injective_id, fun c => ⟨c, RectMap.one, fun y =>
    ⟨by simp [RectMap.apply_one], fun t => (RectMap.twist_one _).symm⟩⟩⟩

/-- A rectilinear embedding of cubes in cubes with its path is a framed embedding. -/
theorem IsRectPair.isEmb1 {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    {γ : C((Fin k × Cube n) × I, GLn n)} (h : IsRectPair j γ) :
    IsEmb1 (Sum.inl k) (Sum.inl l) j γ := by
  refine isEmb1_inl_iff.2 ⟨h.1.1, fun p => ?_, fun c => ?_⟩
  · obtain ⟨c', ρ, hρ⟩ := h.1.exists_rectMap p.1
    rw [h.2 p.1 c' ρ hρ p.2 0]
    exact RectMap.twist_zero ρ
  · obtain ⟨c', ρ, hρ⟩ := h.1.exists_rectMap c
    have hd : ∀ y, HasFDerivAt (fun y => ((fun _ : Fin 1 => (c' : ℝ)), ρ.affine y))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod (RectMap.diagCLM ρ.scale)) y := fun y =>
      (hasFDerivAt_const _ y).prodMk (ρ.hasFDerivAt_affine y)
    refine ⟨1, fun y => ((fun _ : Fin 1 => (c' : ℝ)), ρ.affine y), (contDiff_const.prodMk (contDiff_pi.2 fun i =>
      ((contDiff_apply ℝ ℝ i).const_smul (ρ.scale i)).add contDiff_const)).contDiffOn,
      fun y => ⟨?_, fun v => ⟨j (c, y), RectMap.diagCLM ρ.scale v, ?_⟩⟩⟩
    · rw [hρ y]
      rfl
    · rw [(hd y).fderiv, h.2 c c' ρ hρ y 1]
      refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
      exact RectMap.twist_apply_one ρ v i

/-- The framed embeddings of cubes in a framed manifold are the framed embeddings of the piece of
these cubes in the piece of the manifold. -/
theorem isEmb1_inl_inr_iff {k : ℕ} {M : FramedManifold n} {j : C(Fin k × Cube n, M.support)}
    {γ : C((Fin k × Cube n) × I, GLn n)} :
    IsEmb1 (Sum.inl k) (Sum.inr M) j γ ↔ IsFramedEmbedding M j γ :=
  isEmb1_inl_iff

/-- The space of embeddings of the piece `P` in the piece `Q`: the pairs of a continuous map
`j` between the spaces of points and a continuous family `γ` of paths of invertible matrices
that form a framed embedding, with the compact-open topology. -/
def Emb1 (P Q : Piece n) : Type :=
  {e : C(P.pts, Q.pts) × C(P.pts × I, GLn n) // IsEmb1 P Q e.1 e.2}

namespace Emb1

instance (P Q : Piece n) : TopologicalSpace (Emb1 P Q) := instTopologicalSpaceSubtype

/-- The map of points of an embedding of pieces. -/
def map {P Q : Piece n} (e : Emb1 P Q) : C(P.pts, Q.pts) := e.1.1

/-- The family of paths of invertible matrices of an embedding of pieces. -/
def path {P Q : Piece n} (e : Emb1 P Q) : C(P.pts × I, GLn n) := e.1.2

theorem ext {P Q : Piece n} {e e' : Emb1 P Q} (h₁ : e.map = e'.map) (h₂ : e.path = e'.path) :
    e = e' :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem isOpenEmbedding_map {P Q : Piece n} (e : Emb1 P Q) : IsOpenEmbedding e.map := e.2.1

theorem injective_map {P Q : Piece n} (e : Emb1 P Q) : Function.Injective e.map := e.2.1.injective

/-- The identity embedding of a piece. -/
protected def id (P : Piece n) : Emb1 P P := ⟨(ContinuousMap.id _, 1), isEmb1_id P⟩

/-- The composite of two embeddings of pieces: the maps of points are composed, and the paths
of matrices are multiplied pointwise, the path of the second embedding being taken at the image
point. -/
def comp {P Q R : Piece n} (e' : Emb1 Q R) (e : Emb1 P Q) : Emb1 P R :=
  ⟨(e'.map.comp e.map, (e'.path.comp (e.map.prodMap (ContinuousMap.id I))) * e.path),
    IsEmb1.comp e.2 e'.2⟩

@[simp] theorem comp_map {P Q R : Piece n} (e' : Emb1 Q R) (e : Emb1 P Q) :
    (e'.comp e).map = e'.map.comp e.map := rfl

theorem comp_path_apply {P Q R : Piece n} (e' : Emb1 Q R) (e : Emb1 P Q) (p : P.pts) (t : I) :
    (e'.comp e).path (p, t) = e'.path (e.map p, t) * e.path (p, t) := rfl

@[simp] theorem id_map (P : Piece n) : (Emb1.id P).map = ContinuousMap.id _ := rfl

theorem id_path_apply (P : Piece n) (p : P.pts) (t : I) : (Emb1.id P).path (p, t) = 1 := rfl

theorem comp_id {P Q : Piece n} (e : Emb1 P Q) : e.comp (Emb1.id P) = e :=
  ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun x => by
    obtain ⟨p, t⟩ := x
    rw [comp_path_apply, id_path_apply, mul_one]
    rfl)

theorem id_comp {P Q : Piece n} (e : Emb1 P Q) : (Emb1.id Q).comp e = e :=
  ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun x => by
    obtain ⟨p, t⟩ := x
    rw [comp_path_apply, id_path_apply, one_mul])

theorem comp_assoc {P Q R S : Piece n} (e'' : Emb1 R S) (e' : Emb1 Q R) (e : Emb1 P Q) :
    (e''.comp e').comp e = e''.comp (e'.comp e) :=
  ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun x => by
    obtain ⟨p, t⟩ := x
    rw [comp_path_apply, comp_path_apply, comp_path_apply, comp_path_apply, mul_assoc]
    rfl)

theorem continuous_map (P Q : Piece n) : Continuous (map : Emb1 P Q → C(P.pts, Q.pts)) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_path (P Q : Piece n) :
    Continuous (path : Emb1 P Q → C(P.pts × I, GLn n)) :=
  continuous_snd.comp continuous_subtype_val

theorem continuous_prodMap_id {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] :
    Continuous fun f : C(X, Y) => f.prodMap (ContinuousMap.id I) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- Composition of embeddings of pieces is continuous. -/
theorem continuous_comp (P Q R : Piece n) :
    Continuous fun p : Emb1 Q R × Emb1 P Q => p.1.comp p.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact ContinuousMap.continuous_comp'.comp
      (((continuous_map _ _).comp continuous_snd).prodMk
        ((continuous_map _ _).comp continuous_fst))
  · refine Continuous.mul ?_ ((continuous_path _ _).comp continuous_snd)
    exact ContinuousMap.continuous_comp'.comp
      ((continuous_prodMap_id.comp ((continuous_map _ _).comp continuous_snd)).prodMk
        ((continuous_path _ _).comp continuous_fst))

theorem isEmb1_incl {M M' : FramedManifold n} (h : M.graph ⊆ M'.graph)
    (hs : M.support ⊆ M'.support) (ho : IsOpenEmbedding (Set.inclusion hs)) :
    IsEmb1 (Sum.inr M) (Sum.inr M')
      (⟨Set.inclusion hs, continuous_inclusion hs⟩ : C(M.support, M'.support)) 1 :=
  ⟨ho, fun _ => rfl, fun r _ f _ _ hf hg => ⟨r, f, hf, fun y => ⟨hg y, fun _ _ hw => h hw⟩⟩⟩

theorem support_mono {M M' : FramedManifold n} (h : M.graph ⊆ M'.graph) :
    M.support ⊆ M'.support := fun _ ⟨u, v, hg⟩ => ⟨u, v, h hg⟩

/-- The inclusion of the framed manifold `M` in `M'`, when the framing graph of `M` is a part of
that of `M'` and `M` is open in `M'`: the map of points is the inclusion and the homotopy of
framings is constant. -/
def incl (M M' : FramedManifold n) (h : M.graph ⊆ M'.graph)
    (ho : IsOpenEmbedding (Set.inclusion (support_mono h))) :
    Emb1 (Sum.inr M : Piece n) (Sum.inr M') :=
  ⟨((⟨Set.inclusion (support_mono h), continuous_inclusion _⟩ :
      C(M.support, M'.support)), 1), isEmb1_incl h _ ho⟩

theorem incl_map_coe (M M' : FramedManifold n) (h : M.graph ⊆ M'.graph)
    (ho : IsOpenEmbedding (Set.inclusion (support_mono h))) (p : Piece.pts (Sum.inr M : Piece n)) :
    Piece.incl (Sum.inr M') ((incl M M' h ho).map p) = Piece.incl (Sum.inr M) p := rfl

open Classical in
/-- The inclusion of the framed manifold `M` in `M'`, if there is one: if the framing graph of
`M` is contained in that of `M'` and `M` is open in `M'`.  It is `none` otherwise. -/
def incl? (M M' : FramedManifold n) : Option (Emb1 (Sum.inr M : Piece n) (Sum.inr M')) :=
  if h : ∃ h : M.graph ⊆ M'.graph, IsOpenEmbedding (Set.inclusion (support_mono h)) then
    some (incl M M' h.1 h.2) else none

theorem incl?_eq_some {M M' : FramedManifold n} (h : M.graph ⊆ M'.graph)
    (ho : IsOpenEmbedding (Set.inclusion (support_mono h))) :
    incl? M M' = some (incl M M' h ho) := by
  rw [incl?, dif_pos ⟨h, ho⟩]

theorem incl?_map_coe {M M' : FramedManifold n}
    {e : Emb1 (Sum.inr M : Piece n) (Sum.inr M')} (he : incl? M M' = some e)
    (p : Piece.pts (Sum.inr M : Piece n)) :
    Piece.incl (Sum.inr M') (e.map p) = Piece.incl (Sum.inr M) p := by
  rw [incl?] at he
  split at he
  · obtain rfl := Option.some_injective _ he
    rfl
  · exact absurd he (Option.some_ne_none _).symm

theorem incl?_comp {M M' M'' : FramedManifold n} {e : Emb1 (Sum.inr M : Piece n) (Sum.inr M')}
    {e' : Emb1 (Sum.inr M' : Piece n) (Sum.inr M'')} (he : incl? M M' = some e)
    (he' : incl? M' M'' = some e') : incl? M M'' = some (e'.comp e) := by
  rw [incl?] at he he'
  split at he
  case isFalse => exact absurd he (Option.some_ne_none _).symm
  case isTrue h =>
    split at he'
    case isFalse => exact absurd he' (Option.some_ne_none _).symm
    case isTrue h' =>
      obtain rfl := Option.some_injective _ he
      obtain rfl := Option.some_injective _ he'
      rw [incl?_eq_some (h.1.trans h'.1) (h'.2.comp h.2)]
      exact congrArg some (ext rfl (ContinuousMap.ext fun _ => (one_mul _).symm))

/-- The rectilinear embedding of one cube in one cube given by a rectilinear map of the
cube. -/
def ofRect (ρ : RectMap n) : Emb1 (Sum.inl 1 : Piece n) (Sum.inl 1) :=
  ⟨((⟨fun p => (p.1, ρ.apply p.2),
        continuous_fst.prodMk (ρ.continuous_apply'.comp continuous_snd)⟩ :
      C(Fin 1 × Cube n, Fin 1 × Cube n)),
    (⟨fun p => ρ.twist (p.2 : ℝ), RectMap.continuous_twist.comp
        (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))⟩ :
      C((Fin 1 × Cube n) × I, GLn n))),
    (isRectPair_iff.2 ⟨fun p q h => by
        have h1 : (p.1, ρ.apply p.2) = (q.1, ρ.apply q.2) := h
        exact Prod.ext (Prod.mk.inj h1).1 (ρ.apply_injective (Prod.mk.inj h1).2),
      fun c => ⟨c, ρ, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩ : IsRectPair _ _).isEmb1⟩

theorem ofRect_map_apply (ρ : RectMap n) (p : Fin 1 × Cube n) :
    (ofRect ρ).map p = (p.1, ρ.apply p.2) := rfl

theorem ofRect_path_apply (ρ : RectMap n) (p : Fin 1 × Cube n) (t : I) :
    (ofRect ρ).path (p, t) = ρ.twist (t : ℝ) := rfl

theorem ofRect_one : ofRect (RectMap.one : RectMap n) = Emb1.id _ :=
  ext (ContinuousMap.ext fun p => by
      change (p.1, RectMap.one.apply p.2) = p
      rw [RectMap.apply_one])
    (ContinuousMap.ext fun p => by
      change RectMap.one.twist (p.2 : ℝ) = 1
      exact RectMap.twist_one _)

theorem ofRect_comp (ρ τ : RectMap n) : ofRect (ρ.comp τ) = (ofRect ρ).comp (ofRect τ) :=
  ext (ContinuousMap.ext fun p => by
      change (p.1, (ρ.comp τ).apply p.2) = (p.1, ρ.apply (τ.apply p.2))
      rw [RectMap.apply_comp])
    (ContinuousMap.ext fun p => by
      change (ρ.comp τ).twist (p.2 : ℝ) = ρ.twist (p.2 : ℝ) * τ.twist (p.2 : ℝ)
      exact RectMap.twist_comp ρ τ _)

/-- An embedding between two pieces is *rectilinear* if both are unions of cubes and it is a
rectilinear embedding with its path of diagonal matrices. -/
def IsRect : ∀ {P Q : Piece n}, Emb1 P Q → Prop
  | Sum.inl _, Sum.inl _, e => IsRectPair e.map e.path
  | _, _, _ => False

end Emb1

open TopologicalSpace MonoidalCategory Simplicial

/-- A finite family of pieces: a natural number `k`, lifted to the universe `w`, together with
pieces `P 0, …, P (k - 1)`. -/
def FrFam (n : ℕ) : Type w :=
  Σ k : ULift.{w} ℕ, (Fin k.down → Piece n)

namespace FrFam

variable {n : ℕ}

/-- The number of members of a family. -/
abbrev card (X : FrFam.{w} n) : ℕ := X.1.down

/-- The members of a family. -/
abbrev piece (X : FrFam.{w} n) : Fin X.card → Piece n := X.2

/-- The family with the members `P 0, …, P (k - 1)`. -/
abbrev of {k : ℕ} (P : Fin k → Piece n) : FrFam.{w} n := ⟨⟨k⟩, P⟩

/-- What a morphism of families does to one member `P` of its source: it sends it to the base
point, `Sum.inl`, or it embeds it in a member of the target family. -/
abbrev Slot (P : Piece n) (Y : FrFam.{w} n) : Type :=
  PUnit.{1} ⊕ (Σ j : Fin Y.card, Emb1 P (Y.piece j))

/-- The index in the target family of the member in which a member of the source is embedded,
or `none` if it is sent to the base point. -/
def Slot.index {P : Piece n} {Y : FrFam.{w} n} (s : Slot P Y) : Option (Fin Y.card) :=
  Sum.elim (fun _ => none) (fun s => some s.1) s

/-- Slots for all members of a family `X` are *disjoint* if the embeddings of two different
members of `X` in the same member of `Y` have disjoint images. -/
def Slot.IsDisjoint {X Y : FrFam.{w} n} (f : ∀ i : Fin X.card, Slot (X.piece i) Y) : Prop :=
  ∀ (i i' : Fin X.card) (j : Fin Y.card) (e : Emb1 (X.piece i) (Y.piece j))
    (e' : Emb1 (X.piece i') (Y.piece j)), i ≠ i' → f i = Sum.inr ⟨j, e⟩ →
    f i' = Sum.inr ⟨j, e'⟩ → Disjoint (Set.range e.map) (Set.range e'.map)

/-- A morphism of families from `(P_i)_{i < k}` to `(Q_j)_{j < l}`: for every `i` either the
base point or an index `j` and an embedding of the piece `P_i` in the piece `Q_j`, such that
the embeddings of two different members in the same `Q_j` have disjoint images. -/
def Hom (X Y : FrFam.{w} n) : Type :=
  {f : ∀ i : Fin X.card, Slot (X.piece i) Y // Slot.IsDisjoint f}

/-- The index map of a morphism of families, a map of pointed finite sets. -/
def Hom.index {X Y : FrFam.{w} n} (f : Hom X Y) : Fin X.card → Option (Fin Y.card) :=
  fun i => (f.1 i).index

/-- A slot of a family `Y` followed by a morphism from `Y` to `Z`. -/
def Slot.comp {P : Piece n} {Y Z : FrFam.{w} n} (g : ∀ j : Fin Y.card, Slot (Y.piece j) Z) :
    Slot P Y → Slot P Z :=
  Sum.elim (fun _ => Sum.inl PUnit.unit) fun s =>
    Sum.map id (fun s' : Σ m : Fin Z.card, Emb1 (Y.piece s.1) (Z.piece m) =>
      (⟨s'.1, s'.2.comp s.2⟩ : Σ m : Fin Z.card, Emb1 P (Z.piece m))) (g s.1)

theorem Slot.comp_inl {P : Piece n} {Y Z : FrFam.{w} n}
    (g : ∀ j : Fin Y.card, Slot (Y.piece j) Z) (u : PUnit) :
    Slot.comp (P := P) g (Sum.inl u) = Sum.inl PUnit.unit := rfl

theorem Slot.comp_inr_inl {P : Piece n} {Y Z : FrFam.{w} n}
    (g : ∀ j : Fin Y.card, Slot (Y.piece j) Z) (j : Fin Y.card) (e : Emb1 P (Y.piece j))
    {u : PUnit} (h : g j = Sum.inl u) : Slot.comp g (Sum.inr ⟨j, e⟩) = Sum.inl PUnit.unit := by
  change Sum.map _ _ (g j) = _
  rw [h]
  rfl

theorem Slot.comp_inr_inr {P : Piece n} {Y Z : FrFam.{w} n}
    (g : ∀ j : Fin Y.card, Slot (Y.piece j) Z) (j : Fin Y.card) (e : Emb1 P (Y.piece j))
    {m : Fin Z.card} {e' : Emb1 (Y.piece j) (Z.piece m)} (h : g j = Sum.inr ⟨m, e'⟩) :
    Slot.comp g (Sum.inr ⟨j, e⟩) = Sum.inr ⟨m, e'.comp e⟩ := by
  change Sum.map _ _ (g j) = _
  rw [h]
  rfl

theorem Slot.comp_eq_inr {P : Piece n} {Y Z : FrFam.{w} n}
    {g : ∀ j : Fin Y.card, Slot (Y.piece j) Z} {s : Slot P Y} {m : Fin Z.card}
    {e'' : Emb1 P (Z.piece m)} (h : Slot.comp g s = Sum.inr ⟨m, e''⟩) :
    ∃ (j : Fin Y.card) (e : Emb1 P (Y.piece j)) (e' : Emb1 (Y.piece j) (Z.piece m)),
      s = Sum.inr ⟨j, e⟩ ∧ g j = Sum.inr ⟨m, e'⟩ ∧ e'' = e'.comp e := by
  rcases s with u | ⟨j, e⟩
  · rw [Slot.comp_inl] at h
    exact (Sum.inl_ne_inr h).elim
  · rcases hg : g j with u | ⟨m', e'⟩
    · rw [Slot.comp_inr_inl g j e hg] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [Slot.comp_inr_inr g j e hg] at h
      have h' := Sum.inr.inj h
      obtain rfl : m' = m := congrArg Sigma.fst h'
      exact ⟨j, e, e', rfl, hg, (eq_of_heq (Sigma.mk.inj h').2).symm⟩

theorem Slot.index_comp {P : Piece n} {Y Z : FrFam.{w} n}
    (g : ∀ j : Fin Y.card, Slot (Y.piece j) Z) (s : Slot P Y) :
    (Slot.comp g s).index = s.index.bind fun j => (g j).index := by
  rcases s with u | ⟨j, e⟩
  · rfl
  · rcases hg : g j with u | ⟨m', e'⟩
    · rw [Slot.comp_inr_inl g j e hg]
      change none = (g j).index
      rw [hg]
      rfl
    · rw [Slot.comp_inr_inr g j e hg]
      change some m' = (g j).index
      rw [hg]
      rfl

/-- The slot of a family `Y` given by an optional index `o` of a member of `Y` and optional
embeddings in the members of `Y`: the embedding `e j` in the member with the index `j` if
`o = some j` and `e j` is defined, and the base point otherwise. -/
def Slot.ofOption {P : Piece n} {Y : FrFam.{w} n} (o : Option (Fin Y.card))
    (e : ∀ j : Fin Y.card, Option (Emb1 P (Y.piece j))) : Slot P Y :=
  o.elim (Sum.inl PUnit.unit) fun j =>
    (e j).elim (Sum.inl PUnit.unit) fun ε => Sum.inr ⟨j, ε⟩

theorem Slot.ofOption_none {P : Piece n} {Y : FrFam.{w} n}
    (e : ∀ j : Fin Y.card, Option (Emb1 P (Y.piece j))) :
    Slot.ofOption none e = Sum.inl PUnit.unit := rfl

theorem Slot.ofOption_some_of_eq_none {P : Piece n} {Y : FrFam.{w} n} {j : Fin Y.card}
    {e : ∀ j : Fin Y.card, Option (Emb1 P (Y.piece j))} (h : e j = none) :
    Slot.ofOption (some j) e = Sum.inl PUnit.unit := by
  change (e j).elim _ _ = _
  rw [h]
  rfl

theorem Slot.ofOption_some_of_eq_some {P : Piece n} {Y : FrFam.{w} n} {j : Fin Y.card}
    {e : ∀ j : Fin Y.card, Option (Emb1 P (Y.piece j))} {ε : Emb1 P (Y.piece j)}
    (h : e j = some ε) : Slot.ofOption (some j) e = Sum.inr ⟨j, ε⟩ := by
  change (e j).elim _ _ = _
  rw [h]
  rfl

theorem Slot.ofOption_eq_inr {P : Piece n} {Y : FrFam.{w} n} {o : Option (Fin Y.card)}
    {e : ∀ j : Fin Y.card, Option (Emb1 P (Y.piece j))} {j : Fin Y.card}
    {ε : Emb1 P (Y.piece j)} (h : Slot.ofOption o e = Sum.inr ⟨j, ε⟩) :
    o = some j ∧ e j = some ε := by
  rcases o with _ | j'
  · exact (Sum.inl_ne_inr h).elim
  · rcases he : e j' with _ | ε'
    · rw [Slot.ofOption_some_of_eq_none he] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [Slot.ofOption_some_of_eq_some he] at h
      have h' := Sum.inr.inj h
      obtain rfl : j' = j := congrArg Sigma.fst h'
      exact ⟨rfl, he.trans (congrArg some (eq_of_heq (Sigma.mk.inj h').2))⟩

/-- A slot given by optional data followed by slots given by optional data is given by the
composite data, if the composite embeddings are the composites of the embeddings. -/
theorem Slot.comp_ofOption {P : Piece n} {Y Z : FrFam.{w} n} (o : Option (Fin Y.card))
    (e : ∀ j : Fin Y.card, Option (Emb1 P (Y.piece j))) (o' : Fin Y.card → Option (Fin Z.card))
    (e' : ∀ (j : Fin Y.card) (m : Fin Z.card), Option (Emb1 (Y.piece j) (Z.piece m)))
    (e'' : ∀ m : Fin Z.card, Option (Emb1 P (Z.piece m)))
    (h : ∀ j m, o = some j → o' j = some m →
      e'' m = (e j).bind fun ε => (e' j m).map fun ε' => ε'.comp ε)
    (h' : ∀ j, o = some j → o' j ≠ none → e j ≠ none) :
    Slot.comp (fun j => Slot.ofOption (o' j) (e' j)) (Slot.ofOption o e) =
      Slot.ofOption (o.bind o') e'' := by
  rcases o with _ | j
  · rfl
  · change _ = Slot.ofOption (o' j) e''
    rcases ho' : o' j with _ | m
    · rcases he : e j with _ | ε
      · rw [Slot.ofOption_some_of_eq_none he]
        rfl
      · rw [Slot.ofOption_some_of_eq_some he]
        exact Slot.comp_inr_inl _ j ε (u := PUnit.unit) (by rw [ho']; rfl)
    · have h1 := h j m rfl ho'
      rcases he : e j with _ | ε
      · exact (h' j rfl (by rw [ho']; exact Option.some_ne_none m) he).elim
      · rw [Slot.ofOption_some_of_eq_some he]
        rw [he] at h1
        rcases he' : e' j m with _ | ε'
        · rw [he'] at h1
          rw [Slot.ofOption_some_of_eq_none (e := e'') h1]
          exact Slot.comp_inr_inl _ j ε (u := PUnit.unit)
            (by rw [ho']; exact Slot.ofOption_some_of_eq_none he')
        · rw [he'] at h1
          rw [Slot.ofOption_some_of_eq_some (e := e'') h1]
          exact Slot.comp_inr_inr _ j ε
            (by rw [ho']; exact Slot.ofOption_some_of_eq_some he')

theorem Slot.index_ofOption {P : Piece n} {Y : FrFam.{w} n} (o : Option (Fin Y.card))
    (e : ∀ j : Fin Y.card, Option (Emb1 P (Y.piece j))) (h : ∀ j, o = some j → e j ≠ none) :
    (Slot.ofOption o e).index = o := by
  rcases o with _ | j
  · rfl
  · rcases he : e j with _ | ε
    · exact (h j rfl he).elim
    · rw [Slot.ofOption_some_of_eq_some he]
      rfl

theorem Slot.isDisjoint_id (X : FrFam.{w} n) :
    Slot.IsDisjoint (X := X) (Y := X) fun i => Sum.inr ⟨i, Emb1.id _⟩ :=
  fun _ _ _ _ _ hii' h h' => (hii' ((congrArg Sigma.fst (Sum.inr.inj h)).trans
    (congrArg Sigma.fst (Sum.inr.inj h')).symm)).elim

theorem Slot.isDisjoint_comp {X Y Z : FrFam.{w} n} (f : Hom X Y) (g : Hom Y Z) :
    Slot.IsDisjoint fun i => Slot.comp g.1 (f.1 i) := by
  intro i i' m e e' hii' h h'
  obtain ⟨j, e₁, e₂, h1, h2, rfl⟩ := Slot.comp_eq_inr h
  obtain ⟨j', e₁', e₂', h1', h2', rfl⟩ := Slot.comp_eq_inr h'
  by_cases hj : j = j'
  · subst hj
    have h3 : e₂ = e₂' := by
      have := Sum.inr.inj (h2.symm.trans h2')
      exact eq_of_heq (Sigma.mk.inj this).2
    subst h3
    have hd := f.2 i i' j e₁ e₁' hii' h1 h1'
    rw [Set.disjoint_left] at hd ⊢
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hd ⟨x, rfl⟩ ⟨y, e₂.injective_map hy⟩
  · have hd := g.2 j j' m e₂ e₂' hj h2 h2'
    rw [Set.disjoint_left] at hd ⊢
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hd ⟨e₁.map x, rfl⟩ ⟨e₁'.map y, hy⟩

/-- Slots given by optional data are disjoint if the embeddings that are given for two
different members in the same member have disjoint images. -/
theorem Slot.isDisjoint_ofOption {X Y : FrFam.{w} n} (o : Fin X.card → Option (Fin Y.card))
    (e : ∀ (i : Fin X.card) (j : Fin Y.card), Option (Emb1 (X.piece i) (Y.piece j)))
    (h : ∀ (i i' : Fin X.card) (j : Fin Y.card) (ε : Emb1 (X.piece i) (Y.piece j))
      (ε' : Emb1 (X.piece i') (Y.piece j)), i ≠ i' → o i = some j → o i' = some j →
      e i j = some ε → e i' j = some ε' → Disjoint (Set.range ε.map) (Set.range ε'.map)) :
    Slot.IsDisjoint fun i => Slot.ofOption (o i) (e i) := by
  intro i i' j ε ε' hii' h₁ h₂
  obtain ⟨ho, he⟩ := Slot.ofOption_eq_inr h₁
  obtain ⟨ho', he'⟩ := Slot.ofOption_eq_inr h₂
  exact h i i' j ε ε' hii' ho ho' he he'

/-- The identity of a family embeds every member in itself. -/
def Hom.id (X : FrFam.{w} n) : Hom X X :=
  ⟨fun i => Sum.inr ⟨i, Emb1.id _⟩, Slot.isDisjoint_id X⟩

/-- The composite of two morphisms of families sends a member to the base point if one of the
two does, and composes the two embeddings otherwise. -/
def Hom.comp {X Y Z : FrFam.{w} n} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun i => Slot.comp g.1 (f.1 i), Slot.isDisjoint_comp f g⟩

theorem Hom.id_comp {X Y : FrFam.{w} n} (f : Hom X Y) : (Hom.id X).comp f = f :=
  Subtype.ext (funext fun i => by
    change Sum.map _ _ (f.1 i) = f.1 i
    rcases f.1 i with u | ⟨j, e⟩
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk j) (Emb1.comp_id e)))

theorem Hom.comp_id {X Y : FrFam.{w} n} (f : Hom X Y) : f.comp (Hom.id Y) = f :=
  Subtype.ext (funext fun i => by
    change Slot.comp _ (f.1 i) = f.1 i
    rcases f.1 i with u | ⟨j, e⟩
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk j) (Emb1.id_comp e)))

theorem Hom.comp_assoc {W X Y Z : FrFam.{w} n} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Subtype.ext (funext fun i => by
    change Slot.comp h.1 (Slot.comp g.1 (f.1 i)) =
      Slot.comp (fun j => Slot.comp h.1 (g.1 j)) (f.1 i)
    rcases f.1 i with u | ⟨j, e⟩
    · rfl
    · change Slot.comp h.1 (Slot.comp g.1 (Sum.inr ⟨j, e⟩)) =
        Sum.map _ _ (Slot.comp h.1 (g.1 j))
      rcases hg : g.1 j with u | ⟨m, e'⟩
      · rw [Slot.comp_inr_inl g.1 j e hg]
        rfl
      · rw [Slot.comp_inr_inr g.1 j e hg]
        rcases hh : h.1 m with u | ⟨l, e''⟩
        · rw [Slot.comp_inr_inl h.1 m _ hh, Slot.comp_inr_inl h.1 m _ hh]
          rfl
        · rw [Slot.comp_inr_inr h.1 m _ hh, Slot.comp_inr_inr h.1 m _ hh]
          exact congrArg Sum.inr (congrArg (Sigma.mk l) (Emb1.comp_assoc e'' e' e)))

/-- The category of finite families of pieces. -/
instance instCategory : Category.{0} (FrFam.{w} n) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.comp_assoc

theorem comp_val {X Y Z : FrFam.{w} n} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.card) :
    (f ≫ g).1 i = Slot.comp g.1 (f.1 i) := rfl

theorem id_val (X : FrFam.{w} n) (i : Fin X.card) :
    (𝟙 X : X ⟶ X).1 i = Sum.inr ⟨i, Emb1.id _⟩ := rfl

/-- The topology on the set of morphisms between two families: that of a subspace of the
product over the members of the source of the disjoint unions of a point and the spaces of
embeddings in the members of the target. -/
instance instTopologicalSpaceHom (X Y : FrFam.{w} n) : TopologicalSpace (X ⟶ Y) :=
  instTopologicalSpaceSubtype

theorem Slot.continuous_comp {P : Piece n} {Y Z : FrFam.{w} n} :
    Continuous fun q : (∀ j : Fin Y.card, Slot (Y.piece j) Z) × Slot P Y =>
      Slot.comp q.1 q.2 := by
  refine ProdSumDom.continuous_prod_sum continuous_const ?_
  refine ProdSumDom.continuous_prod_sigma fun j => ?_
  have h : Continuous fun q : Emb1 P (Y.piece j) × Slot (Y.piece j) Z =>
      Sum.map id (fun s' : Σ m : Fin Z.card, Emb1 (Y.piece j) (Z.piece m) =>
        (⟨s'.1, s'.2.comp q.1⟩ : Σ m : Fin Z.card, Emb1 P (Z.piece m))) q.2 := by
    refine ProdSumDom.continuous_prod_sum
      (show Continuous fun p : Emb1 P (Y.piece j) × PUnit.{1} => (Sum.inl p.2 : Slot P Z) from
        continuous_inl.comp continuous_snd) ?_
    refine ProdSumDom.continuous_prod_sigma fun m => ?_
    exact continuous_inr.comp (continuous_sigmaMk.comp
      ((Emb1.continuous_comp P (Y.piece j) (Z.piece m)).comp continuous_swap))
  exact h.comp (continuous_snd.prodMk ((continuous_apply j).comp continuous_fst))

theorem continuous_comp (X Y Z : FrFam.{w} n) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact Slot.continuous_comp.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

theorem isLocallyConstant_hom_index (X Y : FrFam.{w} n) :
    IsLocallyConstant fun f : X ⟶ Y => Hom.index f := by
  let _ : TopologicalSpace (Option (Fin Y.card)) := ⊥
  have : DiscreteTopology (Option (Fin Y.card)) := ⟨rfl⟩
  refine (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => ?_)
  have h : Continuous (Slot.index : Slot (X.piece i) Y → Option (Fin Y.card)) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j => by
      change Continuous fun _ => some j
      exact continuous_const⟩
  exact h.comp ((continuous_apply i).comp continuous_subtype_val)

/-- The category of finite families of pieces is enriched in topological spaces: the morphisms
between two families form a space and composition is continuous. -/
instance instEnrichedOrdinaryCategory : EnrichedOrdinaryCategory TopCat.{0} (FrFam.{w} n) where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ => 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, continuous_comp X Y Z⟩
  id_comp X Y := by ext f; exact Category.id_comp (f : X ⟶ Y)
  comp_id X Y := by ext f; exact Category.comp_id (f : X ⟶ Y)
  assoc W X Y Z := by ext f; exact Category.assoc (f.1 : W ⟶ X) f.2.1 f.2.2
  homEquiv {X Y} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id X := rfl
  homEquiv_comp f g := rfl

/-- The simplicial category of finite families of pieces: the simplicial set of morphisms
between two families is the singular simplicial set of their space of morphisms. -/
instance instSimplicialCategory : SimplicialCategory (FrFam.{w} n) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := FrFam.{w} n) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

theorem homEquiv'_eq {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    SimplicialCategory.homEquiv' X Y f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

theorem homEquiv'_symm_eq {X Y : FrFam.{w} n} (s : (SimplicialCategory.sHom X Y) _⦋0⦌) :
    (SimplicialCategory.homEquiv' X Y).symm s = TopCat.toSSetObj₀Equiv s :=
  (SimplicialCategory.homEquiv' X Y).symm_apply_eq.2
    (by rw [homEquiv'_eq, Equiv.symm_apply_apply])

/-- The functor from finite families of pieces to pointed finite sets that sends a family
`(P_i)_{i < k}` to the pointed set `⟨k⟩` and a morphism to its index map. -/
def indexFunctor (n : ℕ) : FrFam.{w} n ⥤ InfinityCat.FinPtd.{w} where
  obj X := InfinityCat.FinPtd.of X.card
  map f := Hom.index f
  map_id _ := rfl
  map_comp f g := funext fun i => Slot.index_comp g.1 (f.1 i)

theorem isConstantOnEdges_indexFunctor (n : ℕ) :
    CoherentNerve.IsConstantOnEdges (indexFunctor.{w} n) := by
  intro X Y e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact ((isLocallyConstant_hom_index X Y).comp_continuous
    (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y))
      (Opposite.op ⦋1⦌) e).continuous).apply_eq_of_preconnectedSpace _ _

/-- The family with the one member `P`. -/
abbrev single (P : Piece n) : FrFam.{w} n := of fun _ : Fin 1 => P

end FrFam

/-- The ∞-operad of framed manifolds of dimension `n`, framed embeddings and disjoint union,
the operadic nerve of the topological coloured operad of framed manifolds of dimension `n`:
the homotopy coherent nerve of `FrFam n`, the topological category of operators of this operad.
It lies over the nerve of pointed finite sets by `FrOp.proj`.

A colour is a piece: a disjoint union of `k` standard open cubes `(-1, 1)^n` with their standard
framing, for a natural number `k`, or a framed manifold of dimension `n` in some `ℝ^r × ℝ^n`,
given by its framing graph.  An operation from pieces `P_1, …, P_k` to a piece `Q` is a
`k`-tuple of framed embeddings of the `P_i` in `Q` with pairwise disjoint images.  A framed
embedding is a smooth open embedding `j` with a homotopy `γ` from the framing of the source to
the framing pulled back along `j`: read in the framings of the two manifolds, a family of paths
of invertible matrices that start at the identity and end at the differential of `j`
(`IsEmb1`).  The pairs `(j, γ)` have the compact-open topology, in which the differential of `j`
varies continuously, being the end of `γ`.  Embeddings are composed by composing the maps and
multiplying the paths.

An object of the category of operators, a vertex of the simplicial set, is a finite family
`(P_i)_{i < k}` of pieces.  An edge to a family `(Q_j)_{j < l}` is a map of pointed finite sets
`α` from `⟨k⟩` to `⟨l⟩` together with, for every `j`, an operation from the `P_i` with `α i = j`
to `Q_j`.  The simplices of higher dimension carry the paths and homotopies in the spaces of
morphisms that make composition coherent.

See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: lurie-ha p.176
Convention: disjoint union is given as an operad, an operation being framed embeddings with disjoint images; spaces of morphisms are taken as singular complexes; manifolds lie in some ℝ^r × ℝ^n, with unions of standard cubes as colours of their own; embeddings are smooth, with the C¹ compact-open topology. -/
def FrOp (n : ℕ) : SSet.{w} :=
  SimplicialNerve (FrFam.{w} n)

namespace FrOp

variable {n : ℕ}

/-- The structure map of the simplicial set of finite families of pieces, which forgets the
pieces: the map from `FrOp n` to the nerve of the category of pointed finite sets that sends a
vertex `(P_i)_{i < k}` to the pointed set `⟨k⟩` and the edge of a morphism of families to its
index map, the map of pointed sets that sends `i` to the index of the member in which the
member `P_i` is embedded, or to the base point.  On a simplex of higher dimension it records
the index maps of the morphisms between consecutive vertices; these do not depend on the higher
coherence data because the index map is locally constant on the spaces of morphisms.

See more: lurie-ha p.177
See more: lurie-ha p.166
Convention: the forgetful functor from the category of operators to pointed finite sets, applied to homotopy coherent nerves; the base is `InfinityCat.NFin` in the universe of `FrOp n`. -/
def proj (n : ℕ) : FrOp.{w} n ⟶ InfinityCat.NFin.{w} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor n) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (FrFam.isConstantOnEdges_indexFunctor n)
      g.unop S

/-- The finite family of pieces that a vertex of `FrOp n` stands for. -/
def family (S : (FrOp.{w} n) _⦋0⦌) : FrFam.{w} n :=
  S.obj ⟨⟨0⟩⟩

/-- Families and their morphisms in `FrOp n`: the canonical map from the nerve of the ordinary
category underlying the topological category `FrFam n` to its homotopy coherent nerve.  It
sends a family to the vertex that stands for it, a morphism of families to its edge, and a
chain of composable morphisms to the simplex whose coherence data are constant.

See more: standard textbooks -/
def ofNerve (n : ℕ) : nerve (FrFam.{w} n) ⟶ FrOp.{w} n :=
  CoherentNerve.ofNerve (FrFam.{w} n)

/-- The vertex of `FrOp n` given by a family. -/
def vertex (X : FrFam.{w} n) : (FrOp.{w} n) _⦋0⦌ :=
  (ofNerve n).app _ (nerveEquiv.symm X)

/-- The structure map of `FrOp n` on the families and morphisms of the underlying category is
the nerve of the functor that sends a family to its index set. -/
theorem ofNerve_comp_proj (n : ℕ) :
    ofNerve.{w} n ≫ proj n = nerveMap (FrFam.indexFunctor.{w} n) := by
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor (FrFam.isConstantOnEdges_indexFunctor n)
    d.unop.len x

theorem proj_vertex (X : FrFam.{w} n) :
    (proj n).app _ (vertex X) = InfinityCat.NFin.pt X.card :=
  congrArg (fun φ : nerve (FrFam.{w} n) ⟶ InfinityCat.NFin.{w} =>
    φ.app (Opposite.op ⦋0⦌) (nerveEquiv.symm X)) (ofNerve_comp_proj n)

end FrOp

namespace FrFam

variable {n : ℕ}

/-- A slot is *rectilinear* if it is the base point or a rectilinear embedding of cubes in
cubes with its path of diagonal matrices. -/
def Slot.IsRect {P : Piece n} {Y : FrFam.{w} n} (s : Slot P Y) : Prop :=
  Sum.elim (fun _ => True) (fun s => s.2.IsRect) s

/-- A morphism of families is *rectilinear* if all its slots are. -/
def Hom.IsRectilinear {X Y : FrFam.{w} n} (f : X ⟶ Y) : Prop :=
  ∀ i, (f.1 i).IsRect

/-- The morphism of families at a point of a simplex of a space of morphisms. -/
def simplexMap {X Y : FrFam.{w} n} {d : SimplexCategoryᵒᵖ}
    (e : (SimplicialCategory.sHom X Y).obj d) : C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y) :=
  TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d e

end FrFam

/-- The simplices of `FrOp n` all of whose morphisms of families, at every point of the
simplices of their coherence data, are rectilinear. -/
def FrOp.rectilinearPart (n : ℕ) : (FrOp.{w} n).Subcomplex where
  obj d := {S | ∀ (i j : SimplicialThickening (ULift (Fin (d.unop.len + 1)))) (d' : SimplexCategoryᵒᵖ) (e : (i ⟶[SSet] j).obj d'),
    ∀ t, (FrFam.simplexMap ((S.map i j).app d' e) t).IsRectilinear}
  map _ _ h _ _ d' _ t := h _ _ d' _ t

/-- The ∞-category whose objects are the finite disjoint unions of little `n`-cubes and whose
morphisms are the spaces of embeddings that are rectilinear on each component: the category `A`
of Construction 4.1.18, and the underlying ∞-category of the symmetric monoidal envelope of the
little cubes, not the ∞-operad of little cubes itself.  It consists of the simplices of `FrOp n`
that lie over the pointed set `⟨1⟩` and are rectilinear
throughout.  A vertex is the family with the one member that is the disjoint union of `k`
standard open cubes `(-1, 1)^n`, for a natural number `k`, since the identity of a framed
manifold does not count as rectilinear.  An edge from the union of `k` cubes to the union of `l`
cubes is an injective map that is on each cube a rectilinear embedding in one of the `l` cubes,
where each coordinate is rescaled by a positive factor and translated, with its path of diagonal
matrices.  These maps form a space, and the simplices of higher dimension carry the paths and
homotopies in these spaces that make composition coherent.

See more: lurie-classification-tft-cobordism-hypothesis p.90
See more: lurie-ha p.759
Convention: open cubes stand for the disks of Construction 4.1.18, as in Remark 5.1.0.5 of Higher Algebra, which describes this category informally; it is the homotopy coherent nerve of the topological category, realised inside `FrOp n`, each embedding carrying the path of diagonal matrices it determines. -/
def CubeUnions (n : ℕ) : (FrOp.{w} n).Subcomplex :=
  InfinityCat.underlying (FrOp.proj n) ⊓ FrOp.rectilinearPart n

end FactorizationHomology
