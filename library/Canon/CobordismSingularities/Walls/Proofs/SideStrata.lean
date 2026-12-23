import Canon.CobordismSingularities.Reduction.Proofs.StratumMove
import Canon.CobordismSingularities.Reduction.Proofs.StratumPart

/-!
# Parts of strata with given labels, translations and unions of strata

For strata with at most one corner: the part with labels in a set, relabelled and with the values
moved by a linear automorphism, is a stratum; so is a stratum translated in the positions off the
corner; and finitely many strata over the same intervals with disjoint supports have as union a
stratum.  These are the steps that separate the two sides of a domain wall and join them again.

## Main definitions

* `CobordismSingularities.Walls.relabel h g`: new label and moved value of a triple.
* `CobordismSingularities.Walls.translate v`: a triple with its position moved by `v`.

## Main results

* `CobordismSingularities.Walls.isStratum_labelPart`: the part with labels in a set.
* `CobordismSingularities.Walls.isStratum_translate`: translated strata.
* `CobordismSingularities.Walls.isStratum_iUnion`: the union of strata with disjoint supports.
-/

open Bundle HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Walls

variable {r n j c l m : ℕ} {L L' : Type} {K : Fin n → ℕ}

/-- A triple with its label moved by `h` and its value by `g`. -/
def relabel (h : L → L') (g : EuclideanSpace ℝ (Fin (n - j)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - j)))
    (z : StratumGraph n j L l) : StratumGraph n j L' l :=
  (z.1, ⟨WithTopology.toTopology ⊥ (h z.2.proj.ofTopology), g z.2.snd⟩)

/-- A triple with its position moved by `v`. -/
def translate (v : ℕ → ℝ) (z : StratumGraph n j L l) : StratumGraph n j L l :=
  (((z.1.1.1 + v, z.1.1.2), z.1.2), z.2)

/-- The point of the orthant over a point: the absolute values of the first `c` positions. -/
def absCorner (c : ℕ) (x : Total r n l) : Total r n l :=
  (fun p => if (p : ℕ) < c then |x.1 p| else x.1 p, x.2)

/-- It lies in the orthant. -/
theorem absCorner_nonneg (x : Total r n l) (p : Fin r) (hp : (p : ℕ) < c) :
    0 ≤ (absCorner c x).1 p := by
  simp only [absCorner, hp, if_true]
  exact abs_nonneg _

/-- A point of the orthant is its own. -/
theorem absCorner_of_nonneg {x : Total r n l} (h : ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) :
    absCorner c x = x := by
  refine Prod.ext (funext fun p => ?_) rfl
  by_cases hp : (p : ℕ) < c
  · simp [absCorner, hp, abs_of_nonneg (h p hp)]
  · simp [absCorner, hp]

/-- It does not see reflections in the first `c` positions. -/
theorem absCorner_update (x : Total r n l) {p : Fin r} (hp : (p : ℕ) < c) :
    absCorner c ((Function.update x.1 p (-(x.1 p)), x.2) : Total r n l) = absCorner c x := by
  refine Prod.ext (funext fun q => ?_) rfl
  by_cases hq : q = p
  · subst hq
    simp [absCorner, hp]
  · simp [absCorner, hq]

/-- With at most one corner, a symmetric family has the point of the orthant with each point. -/
theorem absCorner_mem {M : Set (Total r n l)} (hM : IsWallSymmetric M c) (hc : c ≤ 1)
    {x : Total r n l} (hx : x ∈ M) : absCorner c x ∈ M := by
  by_cases hneg : ∃ p : Fin r, (p : ℕ) < c ∧ x.1 p < 0
  · obtain ⟨p, hp, hlt⟩ := hneg
    have he : absCorner c x = (Function.update x.1 p (-(x.1 p)), x.2) := by
      refine Prod.ext (funext fun q => ?_) rfl
      by_cases hq : q = p
      · subst hq
        simp [absCorner, hp, abs_of_neg hlt]
      · have : ¬ (q : ℕ) < c := fun hqc => hq (Fin.ext (by omega))
        simp [absCorner, this, hq]
    rw [he]
    exact hM x hx p hp
  · rw [absCorner_of_nonneg fun p hp => not_lt.1 fun hlt => hneg ⟨p, hp, hlt⟩]
    exact hx

/-- It is continuous. -/
theorem continuous_absCorner : Continuous (absCorner (r := r) (n := n) (l := l) c) := by
  refine (continuous_pi fun p => ?_).prodMk continuous_snd
  split
  · exact ((continuous_apply p).comp continuous_fst).abs
  · exact (continuous_apply p).comp continuous_fst

/-- The part of a family on which a continuous two-valued function takes a given value. -/
theorem exists_pBordSimplex_fibre {N : ℕ} (σ : PBordSimplex r N n K l) {f : σ.M → Bool}
    (hf : Continuous f) (b : Bool) :
    ∃ τ : PBordSimplex r N n K l, τ.I = σ.I ∧ τ.M = {x | ∃ h : x ∈ σ.M, f ⟨x, h⟩ = b} ∧
      ∀ x ∈ τ.M, verticalSpace τ.M x = verticalSpace σ.M x := by
  let M' : Set (Total r n l) := {x | ∃ h : x ∈ σ.M, f ⟨x, h⟩ = b}
  have hU : IsClopen (f ⁻¹' {b}) := (isClopen_discrete {b}).preimage hf
  have hnear : ∀ x ∈ M', ∃ W : Set (Ambient r n l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' σ.M ∩ W = Total.toAmbient '' M' ∩ W := by
    rintro x ⟨hx, hxb⟩
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU.2
    obtain ⟨W, hW, rfl⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hO
    have key : ∀ y (hy : y ∈ σ.M), Total.toAmbient y ∈ W ↔ f ⟨y, hy⟩ = b := fun y hy =>
      Set.ext_iff.1 hOU ⟨y, hy⟩
    refine ⟨W, hW, (key x hx).2 hxb, Set.ext fun e => ?_⟩
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
      exact ⟨⟨y, ⟨hy, (key y hy).1 hyW⟩, rfl⟩, hyW⟩
    · rintro ⟨⟨y, ⟨hy, -⟩, rfl⟩, hyW⟩
      exact ⟨⟨y, hy, rfl⟩, hyW⟩
  obtain ⟨C, hC, hCU⟩ := isClosed_induced_iff.1 hU.1
  refine ⟨{
    I := σ.I
    M := M'
    subset_box := fun x hx => σ.subset_box x hx.1
    isBounded := σ.isBounded.subset (Set.image_mono fun _ hx => hx.1)
    isClosed := fun x hx hbox => by
      have h1 : x ∈ σ.M := σ.isClosed x (closure_mono (fun _ h => h.1) hx) hbox
      refine ⟨h1, (Set.ext_iff.1 hCU ⟨x, h1⟩).1 ?_⟩
      exact closure_minimal (fun y hy => (Set.ext_iff.1 hCU ⟨y, hy.1⟩).2 hy.2) hC hx
    proper := fun T hT hTc => by
      have he : M' ∩ Prod.snd ⁻¹' T = σ.M ∩ Prod.snd ⁻¹' T ∩ C := Set.ext fun y =>
        ⟨fun h => ⟨⟨h.1.1, h.2⟩, (Set.ext_iff.1 hCU ⟨y, h.1.1⟩).2 h.1.2⟩,
          fun h => ⟨⟨h.1.1, (Set.ext_iff.1 hCU ⟨y, h.1.1⟩).1 h.2⟩, h.1.2⟩⟩
      rw [he]
      exact (σ.proper T hT hTc).inter_right hC
    submersion := fun x hx => by
      obtain ⟨W, hW, hxW, he⟩ := hnear x hx
      exact (σ.submersion x hx.1).congr_inter hW hxW he
    cut_submersive := fun i j x hx h1 h2 => by
      obtain ⟨W, hW, hxW, he⟩ := hnear x hx
      exact (σ.cut_submersive i j x hx.1 h1 h2).congr_inter hW hxW he },
    rfl, rfl, fun x hx => ?_⟩
  obtain ⟨W, hW, hxW, he⟩ := hnear x hx
  exact (verticalSpace_congr_inter hW hxW he).symm

/-- **The part with labels in a set**: relabelled and with values moved by a linear automorphism,
it is a stratum. -/
theorem isStratum_labelPart {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (hG : IsStratum c I G) (hc : c ≤ 1) (U : Set L)
    (h : L → L') (g : EuclideanSpace ℝ (Fin (n - j)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - j))) :
    IsStratum c I fun β => relabel h g '' (G β ∩ {z | z.2.proj.ofTopology ∈ U}) := by
  classical
  obtain ⟨r, σ, hdisj, hσ⟩ := hG
  choose F hF hlin hFG using fun β => (hσ β).2.2
  let lab : ∀ β, (σ β).M → WithDiscreteTopology L := fun β x =>
    (F β ⟨(absCorner c x.1, 0), ⟨absCorner_mem (hσ β).2.1 hc x.2, Submodule.zero_mem _⟩,
      absCorner_nonneg x.1⟩).proj
  have hlabc : ∀ β, Continuous (lab β) := fun β =>
    (FiberBundle.continuous_proj _ _).comp ((hF β).comp (Continuous.subtype_mk
      ((continuous_absCorner.comp continuous_subtype_val).prodMk continuous_const) _))
  let f : ∀ β, (σ β).M → Bool := fun β x => decide ((lab β x).ofTopology ∈ U)
  have hfc : ∀ β, Continuous (f β) := fun β =>
    (continuous_of_discreteTopology (f := fun a : WithDiscreteTopology L =>
      decide (a.ofTopology ∈ U))).comp (hlabc β)
  choose τ hτI hτM hτV using fun β => exists_pBordSimplex_fibre (σ β) (hfc β) true
  have hlab : ∀ β (q : cornerBundle (σ β).M c), (F β q).proj = lab β ⟨q.1.1, q.2.1.1⟩ := by
    intro β q
    obtain ⟨a, e, he⟩ := hlin β q.1.1 q.2.1.1 q.2.2
    rw [he q rfl]
    show a = _
    simp only [lab]
    rw [he _ (absCorner_of_nonneg q.2.2)]
  have hmem : ∀ β, ∀ q ∈ cornerBundle (τ β).M c, q ∈ cornerBundle (σ β).M c := by
    intro β q hq
    refine ⟨⟨(hτM β ▸ hq.1.1).1, ?_⟩, hq.2⟩
    exact hτV β q.1 hq.1.1 ▸ hq.1.2
  let φ : ∀ β, cornerBundle (τ β).M c → cornerBundle (σ β).M c := fun β q =>
    ⟨q.1, hmem β q.1 q.2⟩
  let T : TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
      (Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) →
      TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
        (Trivial (WithDiscreteTopology L') (EuclideanSpace ℝ (Fin (n - j)))) := fun v =>
    ⟨WithTopology.toTopology ⊥ (h v.proj.ofTopology), g v.snd⟩
  have hT : Continuous T := (Trivial.isInducing_toProd _ _).continuous_iff.2
    (((continuous_of_discreteTopology (f := fun a : WithDiscreteTopology L =>
        (WithTopology.toTopology ⊥ (h a.ofTopology) : WithDiscreteTopology L'))).comp
      (FiberBundle.continuous_proj _ _)).prodMk
        (g.toLinearMap.continuous_of_finiteDimensional.comp
          (continuous_snd.comp (Trivial.isInducing_toProd _ _).continuous)))
  refine ⟨r, τ, fun β β' hne => ?_, fun β => ⟨(hτI β).trans (hσ β).1, fun x hx p hp => ?_,
    T ∘ F β ∘ φ β, hT.comp ((hF β).comp (Continuous.subtype_mk continuous_subtype_val _)),
    fun x hx hpos => ?_, ?_⟩⟩
  · show Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    exact (hdisj hne).mono (fun _ h => h.1) fun _ h => h.1
  · rw [hτM] at hx ⊢
    obtain ⟨hx', hb⟩ := hx
    refine ⟨(hσ β).2.1 x hx' p hp, ?_⟩
    rw [← hb]
    simp only [f, lab, absCorner_update x hp]
  · obtain ⟨a, e, he⟩ := hlin β x (hτM β ▸ hx).1 hpos
    refine ⟨WithTopology.toTopology ⊥ (h a.ofTopology),
      ((LinearEquiv.ofEq _ _ (hτV β x hx)).trans e).trans g, fun q hq => ?_⟩
    show T (F β (φ β q)) = _
    rw [he (φ β q) hq]
    rfl
  · ext z
    constructor
    · rintro ⟨w, ⟨hw, hwU⟩, rfl⟩
      rw [hFG β] at hw
      obtain ⟨q, rfl⟩ := hw
      have hq : q.1 ∈ cornerBundle (τ β).M c := by
        have hx : q.1.1 ∈ (τ β).M := by
          rw [hτM]
          refine ⟨q.2.1.1, ?_⟩
          simp only [f, ← hlab β q, decide_eq_true_eq]
          exact hwU
        exact ⟨⟨hx, (hτV β _ hx).symm ▸ q.2.1.2⟩, q.2.2⟩
      exact ⟨⟨q.1, hq⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨(Set.ext_iff.1 (hFG β) _).2 ⟨φ β q, rfl⟩, ?_⟩, rfl⟩
      have hx := (Set.ext_iff.1 (hτM β) _).1 q.2.1.1
      rw [Set.mem_ofPred_eq, hlab β (φ β q)]
      exact of_decide_eq_true hx.2

/-- **Translated strata**: a stratum moved by a finitely supported vector without components at
the corner is a stratum. -/
theorem isStratum_translate {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (hG : IsStratum c I G) {v : ℕ → ℝ} {N : ℕ}
    (hv : ∀ p, N ≤ p → v p = 0) (hvc : ∀ p < c, v p = 0) :
    IsStratum c I fun β => translate v '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := hG
  let R := max r N
  have hext : ∀ x : Fin r → ℝ, extendZero R (Reduction.pad r R x + fun p : Fin R => v p) =
      extendZero r x + v := by
    intro x
    funext p
    have h1 := congrFun (Reduction.extendZero_pad (le_max_left r N) x) p
    by_cases hp : p < R
    · have hR : p < max r N := hp
      simp only [extendZero, hp, hR, dif_pos, Pi.add_apply] at h1 ⊢
      exact congrArg (· + v p) h1
    · have : N ≤ p := (le_max_right r N).trans (not_lt.1 hp)
      simp only [extendZero, hp, dif_neg, not_false_eq_true, Pi.add_apply] at h1 ⊢
      have hpr : ¬ p < r := fun h => hp (h.trans_le (le_max_left r N))
      simp [hpr, hv p this]
  obtain ⟨τ, hτd, hτ⟩ := Reduction.exists_moved_family (c := c) (c' := c)
    (E := Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j))))
    (fun p => p < c) σ
    (fun β => (hσ β).1) hdisj
    (P := fun _ x => x + v) (P₀ := fun _ x => x)
    (A := fun _ => Reduction.pad r R) (b := fun _ p => v p) contDiff_const contDiff_const
    (fun _ x y e => by
      refine extendZero_injective r ?_
      rw [← Reduction.extendZero_pad (le_max_left r N) x,
        ← Reduction.extendZero_pad (le_max_left r N) y]
      exact congrArg (extendZero R) e)
    (fun s x => hext x) (fun s x => Reduction.extendZero_pad (le_max_left r N) x)
    (fun β => by
      have hb := ((Reduction.pad r R).lipschitz.isBounded_image (σ β).isBounded)
      refine ((hb.add (Bornology.isBounded_singleton (x := fun p : Fin R => v p)))).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      exact Set.add_mem_add ⟨_, ⟨x, hx, rfl⟩, rfl⟩ rfl)
    (fun β x hx p hp => by
      by_cases hpr : p < r
      · refine ⟨(Function.update x.1 ⟨p, hpr⟩ (-(x.1 ⟨p, hpr⟩)), x.2),
          (hσ β).2.1 x hx ⟨p, hpr⟩ hp, rfl, ?_⟩
        rw [Reduction.extendZero_update_neg]
        funext q
        by_cases hq : q = p
        · subst hq
          simp [hvc q hp]
        · simp [hq]
      · refine ⟨x, hx, rfl, funext fun q => ?_⟩
        by_cases hq : q = p
        · subst hq
          simp [extendZero, hpr, hvc q hp]
        · simp [hq])
    (fun β x _ => by
      constructor
      · intro h p hp
        have := h p hp
        simp [hvc p hp, extendZero, p.isLt] at this
        exact this
      · intro h p hp
        by_cases hpr : p < r
        · simpa [hvc p hp, extendZero, hpr] using h ⟨p, hpr⟩ hp
        · simp [hvc p hp, extendZero, hpr])
  refine ⟨r + R, τ, hτd, fun β => ⟨(hτ β).1, fun y hy p hp => (hτ β).2.1 y hy p hp, ?_⟩⟩
  exact (hτ β).2.2.2 (G β) (hσ β).2.2

/-- In all large enough numbers of positions a stratum has doubles. -/
theorem exists_doubles_of_le {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (hG : IsStratum c I G) :
    ∃ r₀ : ℕ, ∀ N, r₀ ≤ N → ∃ σ : Fin m → PBordSimplex N (n - j) n K l,
      Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
      ∀ β, (σ β).I = I ∧ IsWallSymmetric (σ β).M c ∧ IsFramedGraph (σ β) c (G β) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := hG
  refine ⟨r + r, fun N hN => ?_⟩
  obtain ⟨R, rfl⟩ : ∃ R, N = r + R := ⟨N - r, by omega⟩
  have hR : r ≤ R := by omega
  obtain ⟨τ, hτd, hτ⟩ := Reduction.exists_moved_family (c := c) (c' := c)
    (E := Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j))))
    (fun p => p < c) σ
    (fun β => (hσ β).1) hdisj (P := fun _ x => x) (P₀ := fun _ x => x)
    (A := fun _ => Reduction.pad r R) (b := fun _ => 0) contDiff_const contDiff_const
    (fun _ x y e => by
      refine extendZero_injective r ?_
      rw [← Reduction.extendZero_pad hR x, ← Reduction.extendZero_pad hR y]
      exact congrArg (extendZero R) e)
    (fun s x => by rw [add_zero]; exact Reduction.extendZero_pad hR x)
    (fun s x => Reduction.extendZero_pad hR x)
    (fun β => by
      refine ((Reduction.pad r R).lipschitz.isBounded_image (σ β).isBounded).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (add_zero _).symm⟩)
    (fun β x hx p hp => by
      by_cases hpr : p < r
      · exact ⟨_, (hσ β).2.1 x hx ⟨p, hpr⟩ hp, rfl, Reduction.extendZero_update_neg x.1 ⟨p, hpr⟩⟩
      · refine ⟨x, hx, rfl, (Function.update_eq_self_iff.2 ?_).symm⟩
        simp [extendZero, hpr])
    (fun β x _ => by
      constructor
      · intro h p hp
        simpa [extendZero, p.isLt] using h p hp
      · intro h p hp
        by_cases hpr : p < r
        · simpa [extendZero, hpr] using h ⟨p, hpr⟩ hp
        · simp [extendZero, hpr])
  refine ⟨τ, hτd, fun β => ⟨(hτ β).1, fun y hy p hp => (hτ β).2.1 y hy p hp, ?_⟩⟩
  have he : Reduction.moveTriple (fun (_ : ExtSimplex l) x => x) (fun _ x => x) '' G β = G β :=
    Set.image_id _
  exact he ▸ (hτ β).2.2.2 (G β) (hσ β).2.2

/-- With at most one corner, the doubles are disjoint when the supports of the graphs are. -/
theorem disjoint_double_of_support {N : ℕ} {σ σ' : PBordSimplex N (n - j) n K l}
    {G G' : Set (StratumGraph n j L l)} (hc : c ≤ 1) (hs : IsWallSymmetric σ.M c)
    (hs' : IsWallSymmetric σ'.M c) (hG : IsFramedGraph σ c G) (hG' : IsFramedGraph σ' c G')
    (h : Disjoint ((fun z => z.1.1) '' G) ((fun z => z.1.1) '' G')) : Disjoint σ.M σ'.M := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨z, hz, e⟩ := Reduction.exists_mem_graph hG (absCorner_mem hs hc hx) (absCorner_nonneg x)
  obtain ⟨z', hz', e'⟩ :=
    Reduction.exists_mem_graph hG' (absCorner_mem hs' hc hx') (absCorner_nonneg x)
  exact Set.disjoint_left.1 h ⟨z, hz, rfl⟩ ⟨z', hz', e'.trans e.symm⟩

/-- **The union of strata with disjoint supports is a stratum.** -/
theorem isStratum_iUnion {ι : Type} [Finite ι] {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ι → Fin m → Set (StratumGraph n j L l)} (hc : c ≤ 1) (hG : ∀ a, IsStratum c I (G a))
    (hdisj : ∀ a a' β β', (a, β) ≠ (a', β') →
      Disjoint ((fun z => z.1.1) '' G a β) ((fun z => z.1.1) '' G a' β')) :
    IsStratum c I fun β => ⋃ a, G a β := by
  classical
  obtain ⟨M, ⟨e⟩⟩ := Finite.exists_equiv_fin (ι × Fin m)
  choose r₀ hr₀ using fun a => exists_doubles_of_le (hG a)
  obtain ⟨N, hN⟩ := (Set.finite_range r₀).bddAbove
  choose σ hσd hσ using fun a => hr₀ a N (hN ⟨a, rfl⟩)
  have hflat : IsStratum c I fun γ : Fin M => G (e.symm γ).1 (e.symm γ).2 :=
    ⟨N, fun γ => σ (e.symm γ).1 (e.symm γ).2, fun γ γ' hne =>
      disjoint_double_of_support hc (hσ _ _).2.1 (hσ _ _).2.1 (hσ _ _).2.2 (hσ _ _).2.2
        (hdisj _ _ _ _ fun h => hne (e.symm.injective h)),
      fun γ => hσ _ _⟩
  have h := hflat.gamma (m' := m) (Fin.cases 0 fun γ => (e.symm γ).2.succ)
  convert h using 2 with β
  refine Set.Subset.antisymm (Set.iUnion_subset fun a => ?_) (Set.iUnion₂_subset fun γ hγ => ?_)
  · intro z hz
    refine Set.mem_iUnion₂.2 ⟨e (a, β), by simp, ?_⟩
    simpa using hz
  · have : (e.symm γ).2 = β := Fin.succ_injective _ (by simpa using hγ)
    intro z hz
    exact Set.mem_iUnion.2 ⟨(e.symm γ).1, this ▸ hz⟩

end CobordismSingularities.Walls
