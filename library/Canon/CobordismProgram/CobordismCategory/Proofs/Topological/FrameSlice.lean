import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Graphs
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.MemberGraph
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SplitTime
import Canon.Lemmas.CobordismProgram.LongManifold.Extension

/-!
# The members of structured families in the infinite euclidean space

A structured family over an extended simplex is recorded by the graph of its bundle map.  At each
parameter this graph gives a subset of `ℝ^∞` with isomorphisms of planes.  For the graph of a family
of members in `ℝ^(N+1)` it is the graph of the member.

## Main definitions

* `CobordismProgram.Topological.frameSlice G s`: the member at `s` of the structured family `G`.

## Main results

* `CobordismProgram.Topological.frameSlice_valueGraph`
-/

open Set TopCat Bundle HigherBord CobordismProgram.Submanifolds CobordismProgram.Theta
open CobordismProgram.Stages CobordismProgram.Smoothing CobordismProgram.TangentialFibre
open FurtherTheorems.TangentialFibration

noncomputable section

namespace CobordismProgram.Topological

variable {d l N : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}

/-- The triple of a point and a vector of `ℝ^∞`, with the time as first coordinate, and the image
of the vector. -/
def triple (s : ExtSimplex l) (p v : ℕ →₀ ℝ) {x : X} (w : TangentialFibre θ x) :
    GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l :=
  (((fun i ↦ p (i + 1), fun _ ↦ p 0, s), fun i ↦ v (i + 1), fun _ ↦ v 0), ⟨x, w⟩)

/-- The member at `s` of a structured family: the points with the isomorphisms of planes whose
graphs lie in the graph of the family. -/
def frameSlice (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l))
    (s : ExtSimplex l) : Set ((ℕ →₀ ℝ) × FrameSpace θ) :=
  {z | ∀ w : TangentialFibre θ z.2.1.1, triple s z.1 (frameEquiv θ z.2 w) w ∈ G}

/-- The isomorphism of a value is given by its columns. -/
theorem frameEquiv_valueFrame {W : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {y : X × (ℕ → EuclideanSpace ℝ (Fin N))} (h : IsThetaValue θ W y) (w : (θ y.1).1) :
    (frameEquiv θ (valueFrame h) w : ℕ →₀ ℝ) = finiteCoordinates N (columnsMap y.2 w) := by
  have key : (frames θ (valueFrame h)).1.subtype ∘ₗ (frameEquiv θ (valueFrame h)).toLinearMap =
      finiteCoordinates N ∘ₗ columnsMap y.2 ∘ₗ (θ y.1).1.subtype :=
    LinearMap.ext_on_range (span_projColumn_eq_top (θ y.1)) fun m ↦
      DFunLike.coe_injective ((frameEquiv_projColumn θ (valueFrame h) m).trans
        (congrArg (fun v ↦ ⇑(finiteCoordinates N v)) (h.1 m).symm))
  exact LinearMap.congr_fun key w

/-- Points of the space of frames over one point of `X` with the same isomorphism agree. -/
theorem frame_ext {f g : FrameSpace θ} (h : f.1.1 = g.1.1)
    (h' : ∀ w (hw : w ∈ (θ f.1.1).1), (frameEquiv θ f ⟨w, hw⟩ : ℕ →₀ ℝ) =
      frameEquiv θ g ⟨w, h ▸ hw⟩) : f = g := by
  obtain ⟨⟨x, V, c⟩, hf⟩ := f
  obtain ⟨⟨x', V', c'⟩, hg⟩ := g
  obtain rfl : x = x' := h
  obtain rfl : V = V' := StrictLifts.eq_of_coe_eq (frameEquiv θ ⟨(x, V, c), hf⟩)
    (frameEquiv θ ⟨(x, V', c'), hg⟩) fun w ↦ h' w.1 w.2
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (funext fun m ↦ ?_)))
  exact (frameEquiv_projColumn θ ⟨(x, V, c), hf⟩ m).symm.trans ((congrArg DFunLike.coe
    (h' _ _)).trans (frameEquiv_projColumn θ ⟨(x, V, c'), hg⟩ m))

/-- A triple determines the point and the vector of `ℝ^∞` and the image. -/
theorem triple_inj {s s' : ExtSimplex l} {p p' v v' : ℕ →₀ ℝ} {x x' : X} {w : TangentialFibre θ x}
    {w' : TangentialFibre θ x'} (h : triple s p v w = triple s' p' v' w') :
    s = s' ∧ p = p' ∧ v = v' ∧
      (⟨x, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)) = ⟨x', w'⟩ := by
  have ext : ∀ {a b : ℕ →₀ ℝ}, (fun i ↦ a (i + 1)) = (fun i ↦ b (i + 1)) →
      (fun _ : Fin 1 ↦ a 0) = (fun _ ↦ b 0) → a = b := fun h₁ h₂ ↦ Finsupp.ext fun i ↦ by
    cases i with
    | zero => exact congrFun h₂ 0
    | succ i => exact congrFun h₁ i
  simp only [triple, Prod.ext_iff] at h
  exact ⟨h.1.1.2.2, ext h.1.1.1 h.1.1.2.1, ext h.1.2.1 h.1.2.2, h.2⟩

/-- The graph of a family of members consists of the triples of its values. -/
theorem mem_valueGraph_iff {v : ExtSimplex l → Member (kind θ (N + 1))}
    {z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l} :
    z ∈ valueGraph v ↔ ∃ e s y, v s e = some y ∧ ∃ w : TangentialFibre θ y.1,
      z = triple s (finiteCoordinates (N + 1) e) (finiteCoordinates (N + 1)
        (columnsMap y.2 (vec w))) w := by
  have h : ∀ e : EuclideanSpace ℝ (Fin (N + 1)), (extendZero N (splitCoords N e).1,
      (splitCoords N e).2) = (fun i ↦ finiteCoordinates (N + 1) e (i + 1),
        fun _ : Fin 1 ↦ finiteCoordinates (N + 1) e 0) := fun e ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun _ ↦ ?_)
    · simp only [finiteCoordinates_apply, extendZero, Nat.succ_lt_succ_iff]
      rfl
    · rw [finiteCoordinates_apply, dif_pos (Nat.succ_pos N)]
      rfl
  have h' : ∀ e s (y : (kind θ (N + 1)).Value) (w : TangentialFibre θ y.1),
      (((Total.toInf ((splitCoords N e).1, (splitCoords N e).2, s),
        (extendZero N (splitCoords N (columnsMap y.2 (vec w))).1,
          (splitCoords N (columnsMap y.2 (vec w))).2)), ⟨y.1, w⟩) :
            GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l) =
        triple s (finiteCoordinates (N + 1) e) (finiteCoordinates (N + 1)
          (columnsMap y.2 (vec w))) w := fun e s y w ↦
    Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst (h e) :)
      (Prod.ext (congrArg Prod.snd (h e) :) rfl)) (h _)) rfl
  constructor
  · rintro ⟨e, s, y, w, hy, rfl⟩
    exact ⟨e, s, y, hy, w, h' e s y w⟩
  · rintro ⟨e, s, y, hy, w, rfl⟩
    exact ⟨e, s, y, w, hy, (h' e s y w).symm⟩

variable {v : ExtSimplex l → Member (kind θ (N + 1))}

/-- **The members of the graph of a family** are the graphs of the members. -/
theorem frameSlice_valueGraph (hv : Submanifolds.IsFamily (kind θ (N + 1)) d univ v)
    (s : ExtSimplex l) : frameSlice (valueGraph v) s = memberGraph θ (v s) := by
  ext z
  constructor
  · intro hz
    obtain ⟨e, s', y, hy, w₀, h⟩ := mem_valueGraph_iff.1 (hz 0)
    obtain ⟨rfl, he, -, hw⟩ := triple_inj h
    have hmem : (e, s) ∈ familyGraph v := by
      show (v s e).isSome = true
      rw [hy]
      rfl
    obtain rfl : fieldValue v ⟨(e, s), hmem⟩ = y :=
      Option.some_injective _ ((some_fieldValue v _).trans hy)
    refine (mem_memberGraph_iff hv).2 ⟨e, hmem, Prod.ext he
      (frame_ext (congrArg TotalSpace.proj hw) fun w hw ↦ ?_)⟩
    obtain ⟨e', s', y', hy', w', h⟩ := mem_valueGraph_iff.1 (hz (⟨w, hw⟩ : (θ z.2.1.1).1))
    obtain ⟨rfl, he', h₁, h₂⟩ := triple_inj h
    obtain rfl := finiteCoordinates_injective _ (he.symm.trans he')
    obtain rfl := Option.some_injective _ (hy.symm.trans hy')
    have h₃ : vec w' = w := (congrArg (fun p ↦ vec p.snd) h₂).symm
    rw [h₃] at h₁
    have hw' : w ∈ (θ (fieldValue v ⟨(e, s), hmem⟩).1).1 := h₃ ▸ vec_mem w'
    have h₄ := frameEquiv_valueFrame (hv.isAdmissible ⟨(e, s), hmem⟩) ⟨w, hw'⟩
    exact h₁.trans h₄.symm
  · intro hz
    obtain ⟨e, h, rfl⟩ := (mem_memberGraph_iff hv).1 hz
    refine fun w ↦ mem_valueGraph_iff.2 ⟨e, s, fieldValue v ⟨(e, s), h⟩,
      (some_fieldValue v ⟨(e, s), h⟩).symm, w, ?_⟩
    exact congrArg (fun u ↦ triple s _ u w) (frameEquiv_valueFrame (hv.isAdmissible ⟨(e, s), h⟩) w)

/-- Translation in time moves the point of a triple. -/
theorem graphTranslate_triple (c : ℝ) (s : ExtSimplex l) (e : EuclideanSpace ℝ (Fin (N + 1)))
    (v : ℕ →₀ ℝ) {x : X} (w : TangentialFibre θ x) :
    graphTranslate c (triple s (finiteCoordinates (N + 1) e) v w) =
      triple s (finiteCoordinates (N + 1) (e + EuclideanSpace.single 0 c)) v w := by
  rw [map_add, finiteCoordinates_single_zero]
  simp [graphTranslate, triple]

/-- Where the graph of a family agrees with a set invariant under translations in time, so are the
members. -/
theorem apply_add_single_eq (hv : Submanifolds.IsFamily (kind θ (N + 1)) d univ v)
    {C : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 l)}
    (hC : ∀ c, ∀ z ∈ C, graphTranslate c z ∈ C) {s : ExtSimplex l} {I : Set ℝ}
    (h : ∀ z, graphParam z = s → graphTime z ∈ I → (z ∈ valueGraph v ↔ z ∈ C))
    {e : EuclideanSpace ℝ (Fin (N + 1))} {c : ℝ} (he : e 0 ∈ I) (hec : e 0 + c ∈ I) :
    v s (e + EuclideanSpace.single 0 c) = v s e := by
  have key : ∀ {e : EuclideanSpace ℝ (Fin (N + 1))} {c : ℝ} {y}, e 0 ∈ I → e 0 + c ∈ I →
      v s e = some y → v s (e + EuclideanSpace.single 0 c) = some y := by
    intro e c y he hec hy
    have hmem : (e, s) ∈ familyGraph v := by
      show (v s e).isSome = true
      rw [hy]
      rfl
    refine eq_some_of_memberGraph_subset (fun f hf ↦ ?_) hy (Option.some_injective _
      ((some_fieldValue v ⟨(e, s), hmem⟩).trans hy) ▸ hv.isAdmissible ⟨(e, s), hmem⟩)
    rw [← frameSlice_valueGraph hv] at hf ⊢
    have ht : ∀ {e' : EuclideanSpace ℝ (Fin (N + 1))} {u} {w : TangentialFibre θ f.1.1}, e' 0 ∈ I →
        graphTime (triple s (finiteCoordinates (N + 1) e') u w) ∈ I := fun {e'} _ _ he' ↦
      mem_of_eq_of_mem (time_finiteCoordinates e') he'
    refine fun w ↦ (h _ rfl (ht (by simpa using hec))).2 ?_
    exact graphTranslate_triple c s e _ w ▸ hC c _ ((h _ rfl (ht he)).1 (hf w))
  refine Option.ext fun y ↦ ⟨fun hy ↦ ?_, key he hec⟩
  have h₀ : e + EuclideanSpace.single 0 c + EuclideanSpace.single 0 (-c) = e := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  exact (congrArg (v s) h₀).symm.trans (key (by simpa using hec) (by simpa using he) hy)

end CobordismProgram.Topological
