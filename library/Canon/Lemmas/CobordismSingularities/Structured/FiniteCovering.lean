import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPoints
import Mathlib.Topology.Covering.Basic

/-!
# Data of length one are finite coverings

For a singularity datum of length one the source's fibre bundle `p : E → X₁` has compact manifolds
of dimension zero as fibres, so it is a finite covering of the labels; the structures on its
fibres are a map `f : E → X₀` with a fibrewise isomorphism of `ℝ ⊕ ζ₁` onto `f^* ζ₀`.  Here the
points of the links with their labels form such a covering, and the links are exactly the graph of
such a map.

## Main results

* `StructuredSingularityDatum.exists_points`: over a label the link is finitely many points with
  isomorphisms of `ℝ ⊕ ζ₁` with the fibres of `ζ₀`.
* `StructuredSingularityDatum.finite_linkPointsAt`: every fibre is finite.
* `StructuredSingularityDatum.isCoveringMap_linkPoints`: the points of the links form a covering.
* `StructuredSingularityDatum.exists_label_equiv`: the links are the graph of a continuous map of
  labels covered by fibrewise isomorphisms of `ℝ ⊕ ζ₁` with `ζ₀`.
-/

open Bundle HigherBord Filter

open scoped Topology

namespace CobordismSingularities

/-- Every direction is that of a link of codimension one. -/
theorem exists_linkDirection_zero {n : ℕ} (d : Fin n → ℝ) :
    ∃ b v, linkDirection n 0 b v = d := by
  cases n with
  | zero => exact ⟨0, 0, funext fun c => c.elim0⟩
  | succ n =>
    refine ⟨d 0, WithLp.toLp 2 fun a => d a.succ, funext fun c => ?_⟩
    refine Fin.cases ?_ (fun a => ?_) c <;> simp [linkDirection]

namespace StructuredSingularityDatum

variable {n : ℕ} (X : StructuredSingularityDatum n 1)

/-- A label of codimension one with a point of its link. -/
abbrev linkPoints : Set ((X.bundle (Fin.succ (0 : Fin 1))).Base × (ℕ → ℝ)) :=
  {p | (p.1, (p.2, 0)) ∈ X.toStructuredShape.linkVectors 0 0}

/-- The points of the link at a label. -/
abbrev linkPointsAt (x : (X.bundle (Fin.succ (0 : Fin 1))).Base) : Set (ℕ → ℝ) :=
  {e | (x, (e, 0)) ∈ X.toStructuredShape.linkVectors 0 0}

/-- Over a label the link is finitely many points at rest, each with a label and an isomorphism
of `ℝ ⊕ ζ₁` with the fibre of `ζ₀` there, which gives its values. -/
theorem exists_points (x : (X.bundle (Fin.succ (0 : Fin 1))).Base) :
    ∃ (m r : ℕ) (P : Fin m → Fin r → ℝ)
      (a : Fin m → (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Base)
      (g : ∀ β, (ℝ × (X.bundle (Fin.succ (0 : Fin 1))).Fiber x) ≃ₗ[ℝ]
        (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Fiber (a β)),
      ∀ e b w y, (((e, (b, (⟨x, w⟩ : (X.bundle (Fin.succ (0 : Fin 1))).Total))), y) ∈ X.link 0 0 ↔
        ∃ β, e = (extendZero r (P β), 0) ∧ y = ⟨a β, g β (b, w)⟩) := by
  obtain ⟨α, hα⟩ := (X.bundle (Fin.succ (0 : Fin 1))).exists_frame x
  obtain ⟨x₀, B⟩ := α
  obtain rfl : x₀ = x := hα
  obtain ⟨m, r, P, a, g, -, hmem⟩ := X.exists_linkPoints (OrthonormalFrameB.mk x₀ B)
  let L : (ℝ × (X.bundle (Fin.succ (0 : Fin 1))).Fiber x₀) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p => linkDirection n 0 p.1 (B.repr p.2)
      map_add' := fun p p' => by
        funext c
        simp only [linkDirection, map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c p => by
        funext d
        simp only [linkDirection, map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
          Pi.smul_apply]
        split_ifs <;> simp }
  have hL : Function.Bijective L := by
    refine ⟨fun p p' h => ?_, fun d => ?_⟩
    · obtain ⟨h1, h2⟩ := linkDirection_inj ((0 : Fin 1).isLt.trans_le X.length_le) h
      exact Prod.ext h1 (B.repr.injective h2)
    · obtain ⟨b, v, hd⟩ := exists_linkDirection_zero d
      refine ⟨(b, B.repr.symm v), ?_⟩
      show linkDirection n 0 b (B.repr (B.repr.symm v)) = d
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hd
  refine ⟨m, r, P, a, fun β => (LinearEquiv.ofBijective L hL).trans (g β), fun e b w y => ?_⟩
  refine Iff.trans ?_ (hmem e b (B.repr w) y)
  exact Iff.of_eq (congrArg (fun v => ((e, (b, (⟨x₀, v⟩ : (X.bundle (Fin.succ 0)).Total))), y) ∈
    X.link 0 0) (LinearIsometryEquiv.symm_apply_apply B.repr w).symm)

/-- In length one a vector of a link has no component in `ℝ^∞`: the fibres are of dimension
zero. -/
theorem link_vector_eq_zero {e : PointVector} {p : ℝ × (X.bundle (Fin.succ (0 : Fin 1))).Total}
    {y : (X.bundle _).Total} (h : ((e, p), y) ∈ X.link 0 0) : e.2 = 0 := by
  obtain ⟨m, r, P, a, g, hmem⟩ := X.exists_points p.2.proj
  obtain ⟨β, rfl, -⟩ := (hmem e p.1 p.2.2 y).1 h
  rfl

/-- The fibre at a label is finite. -/
theorem finite_linkPointsAt (x : (X.bundle (Fin.succ (0 : Fin 1))).Base) :
    (X.linkPointsAt x).Finite := by
  obtain ⟨m, r, P, a, g, hmem⟩ := X.exists_points x
  refine (Set.finite_range fun β => extendZero r (P β)).subset fun e he => ?_
  obtain ⟨⟨⟨e', b, ⟨x', w⟩⟩, y⟩, hz, he'⟩ := he
  obtain ⟨hx, rfl⟩ := Prod.ext_iff.1 he'
  obtain rfl : x' = x := hx
  obtain ⟨β, hβ, -⟩ := (hmem _ b w y).1 hz
  exact ⟨β, (congrArg Prod.fst hβ).symm⟩

/-- The points of the links with their labels form a covering of the labels with finite
fibres. -/
theorem isCoveringMap_linkPoints : IsCoveringMap fun p : X.linkPoints => p.1.1 := by
  intro x₀
  let I : Set (ℕ → ℝ) := X.linkPointsAt x₀
  have : Finite I := (X.finite_linkPointsAt x₀).to_subtype
  have : DiscreteTopology I := inferInstance
  obtain ⟨U, r, ε, hU, hx₀, -, htriv, -⟩ := (X.isLinkBundle 0).2.2.2 x₀
  obtain ⟨h, g, hh, hg, hinv, -⟩ := htriv 0
  have hvec : ∀ x q, (x, q) ∈ X.toStructuredShape.linkVectors 0 0 → q = (q.1, 0) := fun x q hq => by
    obtain ⟨⟨⟨e, p⟩, y⟩, hz, he⟩ := hq
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 he
    exact Prod.ext rfl (X.link_vector_eq_zero hz)
  have hq : ∀ e ∈ I, ((x₀, (e, 0)) : _ × PointVector) ∈ X.toStructuredShape.linkVectors 0 0 :=
    fun e he => he
  let f : X.linkPoints → (X.bundle (Fin.succ (0 : Fin 1))).Base := fun p => p.1.1
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  let H : f ⁻¹' U ≃ₜ U × I :=
    { toFun := fun p => (⟨f p.1, p.2⟩, ⟨(g (p.1.1.1, (p.1.1.2, 0))).1, by
        have hh' := ((hinv _ p.2).2 _ p.1.2).1
        show (x₀, ((g (p.1.1.1, (p.1.1.2, 0))).1, 0)) ∈ X.toStructuredShape.linkVectors 0 0
        rw [← hvec _ _ hh']
        exact hh'⟩)
      invFun := fun q => ⟨⟨(q.1.1, (h (q.1.1, (q.2.1, 0))).1), by
        have hh' := ((hinv _ q.1.2).1 _ (hq _ q.2.2)).1
        show (q.1.1, ((h (q.1.1, (q.2.1, 0))).1, 0)) ∈ X.toStructuredShape.linkVectors 0 0
        rw [← hvec _ _ hh']
        exact hh'⟩, q.1.2⟩
      left_inv := fun p => by
        have hh' := (hinv _ p.2).2 _ p.1.2
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        show (h (p.1.1.1, ((g (p.1.1.1, (p.1.1.2, 0))).1, 0))).1 = p.1.1.2
        rw [← hvec _ _ hh'.1, hh'.2]
      right_inv := fun q => by
        have hh' := (hinv _ q.1.2).1 _ (hq _ q.2.2)
        refine Prod.ext rfl (Subtype.ext ?_)
        show (g (q.1.1, ((h (q.1.1, (q.2.1, 0))).1, 0))).1 = q.2.1
        rw [← hvec _ _ hh'.1, hh'.2]
      continuous_toFun := by
        refine ((hf.comp continuous_subtype_val).subtype_mk _).prodMk
          (Continuous.subtype_mk (continuous_fst.comp ?_) _)
        exact hg.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2⟩
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_fst.comp ?_)) _) _
        exact hh.comp_continuous (by fun_prop) fun q => ⟨q.1.2, hq _ q.2.2⟩ }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, U, hx₀, hU, hU.preimage hf, H, fun _ => rfl⟩

/-- The links of a datum of length one are the graph of a continuous map of their points to the
regular labels, covered by isomorphisms of a line and the bundle of the singular labels onto the
bundle of the regular ones that vary continuously. -/
theorem exists_label_equiv :
    ∃ (f : X.linkPoints →
        (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Base)
      (e : ∀ p : X.linkPoints,
        (ℝ × (X.bundle (Fin.succ (0 : Fin 1))).Fiber p.1.1) ≃ₗ[ℝ]
          (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Fiber (f p)),
      Continuous f ∧
      X.link 0 0 = Set.range fun q : Σ p : X.linkPoints,
          ℝ × (X.bundle (Fin.succ (0 : Fin 1))).Fiber p.1.1 =>
        (((q.1.1.2, 0), (q.2.1, (⟨q.1.1.1, q.2.2⟩ : (X.bundle (Fin.succ 0)).Total))),
          (⟨f q.1, e q.1 q.2⟩ :
            (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Total)) := by
  have hpt : ∀ p : X.linkPoints,
      ∃ (a : (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Base)
      (e : (ℝ × (X.bundle (Fin.succ (0 : Fin 1))).Fiber p.1.1) ≃ₗ[ℝ]
        (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Fiber a),
      ∀ b w, (((p.1.2, 0), (b, (⟨p.1.1, w⟩ : (X.bundle (Fin.succ (0 : Fin 1))).Total))),
        (⟨a, e (b, w)⟩ :
          (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Total)) ∈
            X.link 0 0 := by
    rintro ⟨⟨x, e⟩, he⟩
    obtain ⟨m, r, P, a, g, hmem⟩ := X.exists_points x
    obtain ⟨⟨⟨e₁, b₁, ⟨x', w₁⟩⟩, y₁⟩, hz, he'⟩ := he
    obtain ⟨hx, rfl⟩ := Prod.ext_iff.1 he'
    obtain rfl : x' = x := hx
    obtain ⟨β, hβ, -⟩ := (hmem _ b₁ w₁ y₁).1 hz
    exact ⟨a β, g β, fun b w => (hmem _ b w _).2 ⟨β, hβ, rfl⟩⟩
  choose f e hfe using hpt
  obtain ⟨G, hGc, hlink⟩ := (X.isLinkBundle 0).1 0
  have huniq : ∀ {q}
      {y y' : (X.bundle ((0 : Fin 1).castLE (Nat.succ_le_succ (0 : Fin 1).isLt.le))).Total},
      (q, y) ∈ X.link 0 0 → (q, y') ∈ X.link 0 0 → y = y' := by
    intro q y y' h h'
    rw [show X.link 0 0 = _ from hlink] at h h'
    obtain ⟨u, hu⟩ := h
    obtain ⟨u', hu'⟩ := h'
    obtain rfl : u = u' := Subtype.ext
      ((congrArg Prod.fst hu).trans (congrArg Prod.fst hu').symm)
    exact (congrArg Prod.snd hu).symm.trans (congrArg Prod.snd hu')
  refine ⟨f, e, ?_, Set.Subset.antisymm ?_ ?_⟩
  · let Z : X.linkPoints → ↥(Prod.fst '' X.link 0 0) := fun p =>
      ⟨((p.1.2, 0), (0, zeroSection (EuclideanSpace ℝ (Fin _)) _ p.1.1)), _, hfe p 0 0, rfl⟩
    have hZ : Continuous Z := ((((continuous_snd.comp continuous_subtype_val).prodMk
      continuous_const).prodMk (continuous_const.prodMk
        ((Trivialization.continuous_zeroSection ℝ).comp
        (continuous_fst.comp continuous_subtype_val)))).subtype_mk _)
    refine ((FiberBundle.continuous_proj _ _).comp (hGc.comp hZ)).congr fun p => ?_
    have hm : ((Z p).1, G (Z p)) ∈ X.link 0 0 :=
      (Set.ext_iff.1 hlink _).2 ⟨Z p, rfl⟩
    exact congrArg TotalSpace.proj (huniq hm (hfe p 0 0))
  · rintro ⟨⟨⟨e₁, u⟩, b, ⟨x, w⟩⟩, y⟩ hz
    obtain rfl : u = 0 := X.link_vector_eq_zero hz
    let p : X.linkPoints := ⟨(x, e₁), _, hz, rfl⟩
    exact ⟨⟨p, b, w⟩, Prod.ext rfl (huniq (hfe p b w) hz)⟩
  · rintro _ ⟨⟨p, b, w⟩, rfl⟩
    exact hfe p b w

end StructuredSingularityDatum

end CobordismSingularities
