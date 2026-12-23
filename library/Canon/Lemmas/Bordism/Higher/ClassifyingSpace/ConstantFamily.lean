/-
Families of bordisms with constant intervals are isomorphic to constant families.
-/
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Nerve
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Transport

/-!
# Families with constant intervals are trivial

A family of embedded bordisms over an extended simplex whose intervals do not depend on the
parameter is isomorphic to the constant family of any of its members.  An orientation of the family
is carried to a constant one.

## Main results

* `HigherBord.IsLevelConnection.isReembedding_comp`: a reembedding of a member of the family extends
  to a reembedding of the family onto a constant one.
* `HigherBord.IsLevelConnection.apply_moveTuple`: orientations are carried to constant ones.
* `HigherBord.PBordSimplex.exists_chainGraph_const`: the isomorphism onto the constant family.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r n d l N : ℕ} {k : Fin d → ℕ} {ν Y : Type}

namespace IsLevelConnection

variable {σ : PBordSimplex r n d k l} {A B : ∀ i, Fin (k i + 1) → ℝ} {O : Set (Ambient r d l)}
  {L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l} {x : Total r d l}

/-- A smooth function on one member of the family, moved to the others. -/
theorem isSmoothAlong_comp (h : IsLevelConnection σ A B O L) (s : ExtSimplex l)
    {g : Total r d l → ℝ} {g' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → ℝ}
    (hg : IsSmoothAlong σ.M g g') : IsSmoothAlong σ.M (fun x => g (movePoint O L s x))
      fun x v => g' (movePoint O L s x) (moveVector O L s x v) := by
  intro x hx
  obtain ⟨H, hH, hHe⟩ := h.exists_contDiff hx s
  obtain ⟨G, hG, hGg⟩ := hg _ (h.movePoint_mem hx s)
  have hc : Tendsto (transport O L s) (𝓝 x.toAmbient) (𝓝 (movePoint O L s x).toAmbient) := by
    rw [h.toAmbient_movePoint hx]
    exact (hH.continuous.continuousAt.congr hHe.symm).tendsto
  refine ⟨G ∘ H, hG.comp hH, ?_⟩
  filter_upwards [hHe.eventually_nhds, hc.eventually hGg] with e he he' y hy hye
  subst hye
  obtain ⟨h₁, h₂⟩ := he' _ (h.movePoint_mem hy s) (h.toAmbient_movePoint hy s)
  refine ⟨h₁.trans (congrArg G he.self_of_nhds), fun v hv => ?_⟩
  obtain ⟨h₃, h₄, -⟩ := h.fderiv_transport hy s hv
  rw [h₂ _ h₄, ← h₃, fderiv_comp _ (hG.differentiable (by simp) _) (hH.differentiable (by simp) _),
    EventuallyEq.fderiv_eq he, he.self_of_nhds]
  rfl

/-- A reembedding of a family, taken on the member at `s` only, gives a reembedding of the family
onto a constant family. -/
theorem isReembedding_comp (h : IsLevelConnection σ A B O L) (s : ExtSimplex l)
    {φ : Total r d l → PointInf d} {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}
    (hφ : IsReembedding σ φ φ') : IsReembedding σ (fun x => φ (movePoint O L s x))
      fun x v => φ' (movePoint O L s x) (moveVector O L s x v) where
  smooth_fst i := h.isSmoothAlong_comp s (hφ.smooth_fst i)
  smooth_snd a := h.isSmoothAlong_comp s (hφ.smooth_snd a)
  finite := by
    obtain ⟨N, hN⟩ := hφ.finite
    exact ⟨N, fun i hi x hx => ⟨(hN i hi _ (h.movePoint_mem hx s)).1, fun v hv =>
      (hN i hi _ (h.movePoint_mem hx s)).2 _ (h.fderiv_transport hx s hv).2.1⟩⟩
  bounded := by
    obtain ⟨C, hC⟩ := hφ.bounded
    exact ⟨C, fun x hx => hC _ (h.movePoint_mem hx s)⟩
  injective x hx y hy hs hxy := by
    have h₁ := hφ.injective _ (h.movePoint_mem hx s) _ (h.movePoint_mem hy s) rfl hxy
    rw [← h.movePoint_movePoint hx s, ← h.movePoint_movePoint hy s, h₁, hs]
  immersive x hx v hv h0 := h.eq_zero_of_moveVector hx hv
    (hφ.immersive _ (h.movePoint_mem hx s) _ (h.fderiv_transport hx s hv).2.1 h0)
  cut i j x hx h₁ h₂ b hb := by
    rw [h.a_eq] at h₁
    rw [h.b_eq] at h₂
    have h₃ := (h.movePoint_height hx h₁ h₂ s le_rfl).1
    obtain ⟨h₄, h₅⟩ := h.movePoint_height hx h₁ h₂ s hb
    obtain ⟨h₆, h₇⟩ := hφ.cut i j _ (h.movePoint_mem hx s) ((h.a_eq i j _).trans_le (h₃ ▸ h₁))
      ((h₃ ▸ h₂).trans_eq (h.b_eq i j _).symm) b hb
    exact ⟨h₆.trans h₄, fun v hv => (h₇ _ (h.fderiv_transport hx s hv).2.1).trans (h₅ v hv)⟩
  below i j x hx h₁ := by
    rw [h.a_eq] at h₁ ⊢
    exact (hφ.below i j _ (h.movePoint_mem hx s)
      ((h.movePoint_lt hx h₁ s).trans_eq (h.a_eq i j _).symm)).trans_eq (h.a_eq i j _)
  above i j x hx h₁ := by
    rw [h.b_eq] at h₁ ⊢
    exact (h.b_eq i j _).symm.trans_lt (hφ.above i j _ (h.movePoint_mem hx s)
      ((h.b_eq i j _).trans_lt (h.lt_movePoint hx h₁ s)))

/-- Transport of a tuple of vectors along a member of the family to the member at `s`. -/
def moveTuple (h : IsLevelConnection σ A B O L) (s : ExtSimplex l) (q : verticalTuples ν σ.M) :
    verticalTuples ν σ.M :=
  ⟨(movePoint O L s q.1.1, fun a => moveVector O L s q.1.1 (q.1.2 a)), h.movePoint_mem q.2.1 s,
    fun a => (h.fderiv_transport q.2.1 s (q.2.2 a)).2.1⟩

/-- Transport of a tuple back to its member is the inverse. -/
theorem moveTuple_moveTuple (h : IsLevelConnection σ A B O L) (s : ExtSimplex l)
    (q : verticalTuples ν σ.M) : h.moveTuple q.1.1.2.2 (h.moveTuple s q) = q :=
  Subtype.ext (Prod.ext (h.movePoint_movePoint q.2.1 s)
    (funext fun a => (h.fderiv_transport q.2.1 s (q.2.2 a)).2.2))

/-- Transport keeps linear independence. -/
theorem linearIndependent_moveTuple (h : IsLevelConnection σ A B O L) (s : ExtSimplex l)
    {q : verticalTuples ν σ.M} (hq : LinearIndependent ℝ q.1.2) :
    LinearIndependent ℝ (h.moveTuple s q).1.2 := by
  let T : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
    (LinearMap.prodMap LinearMap.id (LinearMap.fst ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) ∘ₗ
      (fderiv ℝ (transport O L s) q.1.1.toAmbient : Ambient r d l →ₗ[ℝ] Ambient r d l) ∘ₗ
      (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)))
  exact hq.map (f := T) (Submodule.disjoint_def.2 fun v hv hTv => h.eq_zero_of_moveVector q.2.1
    (Submodule.span_le.2 (range_subset_iff.2 fun a => q.2.2 a) hv) hTv)

/-- Transport keeps the functions of tuples that are locally constant at the linearly independent
tuples and constant at the other ones, such as orientations. -/
theorem apply_moveTuple (h : IsLevelConnection σ A B O L) {f : verticalTuples ν σ.M → Y}
    (hf : ∀ q, LinearIndependent ℝ q.1.2 → ∀ᶠ q' in 𝓝 q, f q' = f q)
    (hf₀ : ∀ q q', ¬ LinearIndependent ℝ q.1.2 → ¬ LinearIndependent ℝ q'.1.2 → f q = f q')
    (s : ExtSimplex l) (q : verticalTuples ν σ.M) : f (h.moveTuple s q) = f q := by
  by_cases hq : LinearIndependent ℝ q.1.2
  · have hg : Continuous fun s => h.moveTuple s q := Continuous.subtype_mk ((continuous_fst.comp
      (h.continuous_movePoint q.2.1 0)).prodMk (continuous_pi fun a =>
        continuous_snd.comp (h.continuous_movePoint q.2.1 (q.1.2 a)))) _
    have hloc : IsLocallyConstant fun s => f (h.moveTuple s q) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
        hg.continuousAt.eventually (hf _ (h.linearIndependent_moveTuple s hq))
    have := ExtSimplex.pathConnectedSpace l
    refine (hloc.apply_eq_of_preconnectedSpace s q.1.1.2.2).trans (congrArg f (Subtype.ext ?_))
    obtain ⟨h₁, h₂⟩ := h.movePoint_self q.2.1
    exact Prod.ext h₁ (funext fun a => h₂ (q.1.2 a))
  · refine hf₀ _ _ (fun hs => hq ?_) hq
    exact h.moveTuple_moveTuple s q ▸ h.linearIndependent_moveTuple q.1.1.2.2 hs

end IsLevelConnection

/-- **Families with constant intervals are trivial.**  Let a family of bordisms have intervals that
do not depend on the parameter, and let it carry an orientation, or another function of tuples of
vectors that is locally constant at the independent tuples.  Then every chain of isomorphisms given
by reembeddings of the family is isomorphic to the constant chain of its member at a vertex.  The
isomorphism is the identity on this member, and on the parts of the family over intervals that do
not depend on the parameter. -/
theorem PBordSimplex.exists_chainGraph_const (σ : PBordSimplex r n d k l)
    (ha : ∀ i j s s', (σ.I i).a j s = (σ.I i).a j s')
    (hb : ∀ i j s s', (σ.I i).b j s = (σ.I i).b j s') {f : verticalTuples ν σ.M → Y}
    (hf : ∀ q, LinearIndependent ℝ q.1.2 → ∀ᶠ q' in 𝓝 q, f q' = f q)
    (hf₀ : ∀ q q', ¬ LinearIndependent ℝ q.1.2 → ¬ LinearIndependent ℝ q'.1.2 → f q = f q')
    {φ : Fin (N + 1) → Total r d l → PointInf d}
    {φ' : Fin (N + 1) → Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}
    (hφ : ∀ i, IsReembedding σ (φ i) (φ' i)) (p : Fin (l + 1)) :
    ∃ ψ ψ', (∀ i, IsReembedding σ (ψ i) (ψ' i)) ∧
      chainGraph ψ ψ' f = {z | ((z.1.1, ExtSimplex.map (fun _ : Fin (l + 1) => p) z.1.2), z.2) ∈
        chainGraph φ φ' f} ∧
      ∀ x ∈ σ.M, (x.2.2 = ExtSimplex.vertex p ∨ ∃ i j, (σ.I i).a j x.2.2 ≤ x.2.1 i ∧
          x.2.1 i ≤ (σ.I i).b j x.2.2 ∧ ∀ y ∈ σ.M, (σ.I i).a j y.2.2 ≤ y.2.1 i →
            y.2.1 i ≤ (σ.I i).b j y.2.2 → ∀ s, (y.1, y.2.1, s) ∈ σ.M) →
        ∀ i, ψ i x = φ i (x.1, x.2.1, ExtSimplex.vertex p) ∧
          ∀ v ∈ verticalSpace σ.M x, ψ' i x v = φ' i (x.1, x.2.1, ExtSimplex.vertex p) v := by
  set s := ExtSimplex.vertex p
  obtain ⟨O, L, h⟩ := σ.exists_isLevelConnection (A := fun i j => (σ.I i).a j s)
    (B := fun i j => (σ.I i).b j s) (fun i j t => ha i j t s) fun i j t => hb i j t s
  have hs : ∀ t, ExtSimplex.map (fun _ : Fin (l + 1) => p) t = s := fun t => by
    rw [show (fun _ : Fin (l + 1) => p) = (fun _ : Fin 1 => p) ∘ fun _ => 0 from rfl,
      ExtSimplex.map_comp, ExtSimplex.eq_vertex_zero (ExtSimplex.map _ t), ExtSimplex.map_vertex]
  refine ⟨fun i x => φ i (movePoint O L s x), fun i x v => φ' i (movePoint O L s x)
    (moveVector O L s x v), fun i => h.isReembedding_comp s (hφ i), Set.ext fun z => ?_, ?_⟩
  · constructor
    · rintro ⟨q, rfl⟩
      exact ⟨h.moveTuple s q, Prod.ext (Prod.ext rfl (hs _).symm) (h.apply_moveTuple hf hf₀ s q)⟩
    · rintro ⟨q, hq⟩
      have hqs : q.1.1.2.2 = s := (congrArg (fun w => w.1.2) hq).trans (hs _)
      have hq' := h.moveTuple_moveTuple z.1.2 q
      rw [hqs] at hq'
      refine ⟨h.moveTuple z.1.2 q, Prod.ext (Prod.ext ?_ rfl) ?_⟩
      · refine Eq.trans ?_ (congrArg (fun w => w.1.1) hq)
        exact congrArg (fun q : verticalTuples ν σ.M =>
          fun i => (φ i q.1.1, fun a => φ' i q.1.1 (q.1.2 a))) hq'
      · exact (h.apply_moveTuple hf hf₀ _ q).trans (congrArg Prod.snd hq)
  · rintro x hx (hxs | ⟨i, j, h₁, h₂, hM⟩) c
    · obtain ⟨h₃, h₄⟩ := h.movePoint_self hx
      rw [hxs] at h₃ h₄
      have h₅ : (x.1, x.2.1, s) = x := Prod.ext rfl (Prod.ext rfl hxs.symm)
      rw [h₅]
      exact ⟨congrArg (φ c) h₃, fun v _ => congrArg₂ (φ' c) h₃ (h₄ v)⟩
    · obtain ⟨h₃, h₄⟩ := h.movePoint_of_const (fun y hy h₅ h₆ => hM y hy ((ha i j _ _).trans_le h₅)
        (h₆.trans_eq (hb i j _ _))) hx ((ha i j _ _).trans_le h₁) (h₂.trans_eq (hb i j _ _)) s
      exact ⟨congrArg (φ c) h₃, fun v hv => congrArg₂ (φ' c) h₃ (h₄ v hv)⟩

end HigherBord
