/-
The class of a filling with a diagram of empty output link added to it.
-/
import Canon.Models.LasagnaBall.Insertion
import Canon.Lemmas.Lasagna.SphereSquare.Dots.AddDiagram

/-!
# Adding a diagram of known value

A ball with empty link is linear in its label, all bidegrees taken together, and the class of a
filling is that of itself with such a ball labelled by the value of the empty diagram.  So a
diagram whose value is `c` times the empty one can be added in a ball away from a filling at the
cost of the factor `c`.

## Main results

* `Lasagna.SkeinModule.mk_ofFilling_update`: linearity in a label, the balls in any finite type.
* `Lasagna.SkeinModule.exists_labelMap`: linearity in all bidegrees of one label.
* `Lasagna.SkeinModule.mk_addDiagram`: the class after adding a diagram.
-/

open scoped Manifold ContDiff DirectSum
open Set Metric Function

noncomputable section

namespace Lasagna.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}
  {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- The class is linear in each label, the balls being indexed by any finite type. -/
theorem mk_ofFilling_update {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι] {L : ι → SphereLink}
    (F : Filling o bd L) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) (i : ι) (a b : R)
    (x y : A.space (L i) (d i)) :
    (mk (LabelledFilling.ofFilling F d (update v i (a • x + b • y))) : SkeinModule A o bd) =
      a • mk (LabelledFilling.ofFilling F d (update v i x)) +
        b • mk (LabelledFilling.ofFilling F d (update v i y)) := by
  obtain ⟨j, rfl⟩ := (monoEquivOfFin ι rfl).surjective i
  let q := monoEquivOfFin ι rfl
  have key : ∀ z : A.space (L (q j)) (d (q j)),
      (fun k => update v (q j) z (q k)) = update (fun k => v (q k)) j z := fun z =>
    update_comp_eq_of_injective' (g := v) q.injective j z
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inl ?_)))
  refine ⟨_, _, F.reindex q.toEquiv, fun k => d (q k), fun k => v (q k), j, a, b, x, y, ?_⟩
  simp only [LabelledFilling.ofFilling, key, q, Finsupp.smul_single_one]
  rfl

/-- The class as a linear function of the label of the ball `none`, its bidegrees together. -/
theorem exists_labelMap {ι : Type} [Fintype ι] [LinearOrder (Option ι)] {K : SphereLink} {L : ι → SphereLink}
    (F : Filling o bd fun i : Option ι => i.elim K L) (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    ∃ Φ : (⨁ p, A.space K p) →ₗ[R] SkeinModule A o bd, ∀ p (x : A.space K p),
      Φ (DirectSum.of (fun q => A.space K q) p x) =
        mk (LabelledFilling.ofFilling F (fun i : Option ι => i.elim p d) fun i => match i with
          | none => x
          | some j => v j) := by
  classical
  let lab : ∀ p, A.space K p →
      ∀ i : Option ι, A.space (i.elim K L) (i.elim p d) := fun p x i => match i with
    | none => x
    | some j => v j
  let φ : ∀ p, A.space K p → SkeinModule A o bd := fun p x =>
    mk (LabelledFilling.ofFilling F (fun i : Option ι => i.elim p d) (lab p x))
  have hu : ∀ p (x y : A.space K p), update (lab p y) none x = lab p x := fun p x y => by
    funext i
    match i with
    | none => exact update_self ..
    | some j => exact update_of_ne (by simp) ..
  have hlin : ∀ p (a b : R) (x y : A.space K p), φ p (a • x + b • y) = a • φ p x + b • φ p y := by
    intro p a b x y
    have h := mk_ofFilling_update F (fun i : Option ι => i.elim p d) (lab p 0) none a b x y
    have h' : ∀ z : A.space K p, update (lab p 0) none z = lab p z := fun z => hu p z 0
    have h'' : ∀ z : A.space K p, φ p z = mk (LabelledFilling.ofFilling F
        (fun i : Option ι => i.elim p d) (update (lab p 0) none z)) := fun z =>
      congrArg (fun l => mk (LabelledFilling.ofFilling F _ l)) (h' z).symm
    rw [h'' x, h'' y, h'' (a • x + b • y)]
    exact h
  refine ⟨DirectSum.toModule R (ℤ × ℤ) _ fun p =>
    { toFun := φ p
      map_add' := fun x y => by simpa using hlin p 1 1 x y
      map_smul' := fun a x => by simpa using hlin p a 0 x 0 }, fun p x => ?_⟩
  exact DirectSum.toModule_lof (M := fun q => A.space K q) R p x

/-- Inserting a diagram keeps the class, the ball being labelled by its value. -/
theorem mk_of_isInsertion {n₁ n₂ : ℕ} {L₁ : Fin n₁ → SphereLink} {L₂ : Fin n₂ → SphereLink}
    {K : SphereLink} (D : Diagram L₁ K)
    (F₂ : Filling o bd fun i : Option (Fin n₂) => i.elim K L₂)
    (F : Filling o bd (Sum.elim L₁ L₂)) (d₁ : Fin n₁ → ℤ × ℤ) (d₂ : Fin n₂ → ℤ × ℤ)
    (v₁ : ∀ i, A.space (L₁ i) (d₁ i)) (v₂ : ∀ i, A.space (L₂ i) (d₂ i))
    (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface) :
    letI := sumOrder (Fin n₁) (Fin n₂)
    letI := optionOrder (Fin n₂)
    mk (LabelledFilling.ofFilling (A := A) F (Sum.elim d₁ d₂) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) =
      mk (LabelledFilling.ofFilling (A := A) F₂
        (fun i : Option (Fin n₂) => i.elim (D.surface.degree N d₁) d₂) fun i => match i with
          | none => A.evaluate D d₁ v₁
          | some j => v₂ j) := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr ?_))
  exact ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, h, rfl⟩

/-- **Adding a diagram of known value.**  Let `F₂` be a filling with labels and a further ball
with empty link, and let `F` be made from it by inserting there a diagram whose value on some
labels is `c` times that of the empty diagram.  Then `F` with these labels has `c` times the
class of the filling without the further ball. -/
theorem mk_addDiagram {n₁ n : ℕ} {L₁ : Fin n₁ → SphereLink} {L : Fin n → SphereLink}
    (F₀ : Filling o bd L) (D : Diagram L₁ SphereLink.empty)
    (F₂ : Filling o bd fun i : Option (Fin n) => i.elim SphereLink.empty L)
    (hF₂ : ∀ i, F₂.ball (some i) = F₀.ball i) (hS : F₂.surface = F₀.surface)
    (F : Filling o bd (Sum.elim L₁ L)) (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface)
    (d₁ : Fin n₁ → ℤ × ℤ) (v₁ : ∀ i, A.space (L₁ i) (d₁ i)) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) (c : R)
    (hval : DirectSum.of (fun p => A.space SphereLink.empty p) (D.surface.degree N d₁)
        (A.evaluate D d₁ v₁) =
      c • DirectSum.of (fun p => A.space SphereLink.empty p)
        (Diagram.empty.surface.degree N (Fin.elim0 : Fin 0 → ℤ × ℤ))
        (A.evaluate Diagram.empty Fin.elim0 fun i => i.elim0)) :
    letI := sumOrder (Fin n₁) (Fin n)
    mk (LabelledFilling.ofFilling (A := A) F (Sum.elim d₁ d) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v j) = c • mk ⟨n, L, F₀, d, v⟩ := by
  let _ := sumOrder (Fin n₁) (Fin n)
  let _ := sumOrder (Fin 0) (Fin n)
  let _ := optionOrder (Fin n)
  obtain ⟨Φ, hΦ⟩ := exists_labelMap F₂ d v
  have hbS : Disjoint (F₂.ball none).image F₀.surface.carrier := by
    rw [disjoint_comm, disjoint_iff_inter_eq_empty, ← hS]
    exact (F₂.inter_image' none).trans (by simp)
  obtain ⟨F₂', F', hins, hnone, hsome, hS', hF', -⟩ := F₀.exists_addDiagram Diagram.empty
    (F₂.ball none) (fun i => hF₂ i ▸ F₂.disjoint' (Option.some_ne_none i).symm) hbS
  have hins' : IsInsertion Diagram.empty F₂.ball F₂.surface F'.ball F'.surface := by
    rw [hS, ← hS']
    have hball : F₂.ball = F₂'.ball := funext fun i => match i with
      | none => hnone.symm
      | some i => (hF₂ i).trans (hsome i).symm
    rw [hball]
    exact hins
  have e₁ := mk_of_isInsertion D F₂ F d₁ d v₁ v h
  have e₂ := mk_of_isInsertion (A := A) Diagram.empty F₂ F' Fin.elim0 d (fun i => i.elim0) v hins'
  have hsurf : F'.surface = F₀.surface := by
    obtain ⟨hc, hf, hn⟩ := hins'.2.2
    refine Surface.ext ?_ ?_ ?_ ?_
    · simpa [hS, Diagram.empty, Surface.empty] using hc
    · rw [F'.boundary_eq', F₀.boundary_eq']
      congr 1
      simp [iUnion_sum, hF']
    · simpa [hS, Diagram.empty, Surface.empty] using hf
    · simpa [hS, Diagram.empty, Surface.empty] using hn
  have e₃ := mk_eq_mk_ofFilling (⟨n, L, F₀, d, v⟩ : LabelledFilling A o bd) F'
    (Equiv.emptySum (Fin 0) (Fin n)).symm (fun a b hab => Sum.Lex.inr_lt_inr_iff.2 hab) (fun _ => rfl)
    (fun i p _ => congrArg (fun β : Ball o => β.toFun p) (hF' i)) hsurf
    (Sum.elim Fin.elim0 d) (fun i => match i with
      | .inl j => j.elim0
      | .inr j => v j) (fun _ => rfl) fun _ => HEq.rfl
  refine Eq.trans ?_ ((congrArg Φ hval).trans ?_)
  · refine e₁.trans (Eq.trans ?_ (hΦ _ _).symm)
    exact congrArg (fun l => mk (LabelledFilling.ofFilling F₂ _ l))
      (funext fun i => by cases i <;> rfl)
  · rw [map_smul, hΦ, e₃]
    refine congrArg (c • ·) ((Eq.trans ?_ e₂.symm).trans ?_)
    · exact congrArg (fun l => mk (LabelledFilling.ofFilling F₂ _ l))
        (funext fun i => by cases i <;> rfl)
    · exact congrArg (fun l => mk (LabelledFilling.ofFilling F' _ l))
        (funext fun i => by rcases i with j | j <;> first | exact j.elim0 | rfl)

end Lasagna.SkeinModule

end
