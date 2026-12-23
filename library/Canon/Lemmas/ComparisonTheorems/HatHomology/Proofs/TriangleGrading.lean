/-
Lemmas only: the gradings of generators pass along triangles through a generator with all loops.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Partners
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerTheory.Invariance.Proofs.CollapseClasses

/-!
# Gradings along triangles

Let three families of circles cross pairwise, and let the loops at a generator `θ` of the second and
the third take all jumps across the circles of either family, with index zero and multiplicity zero
at the basepoints and marks.  Then two triangles through `θ` with one corner in common differ by a
class of disks, and a graded part of the first pair of families has one of the first and the third
family: the gradings fall along a triangle by its index and its multiplicities.

## Main definitions

* `ComparisonTheorems.HatHomology.HasAllJumps b c K θ`: the loops at `θ`.

## Main results

* `ComparisonTheorems.HatHomology.exists_class_triangle_sub_target`: two triangles with one last corner.
* `ComparisonTheorems.HatHomology.exists_gradedPart_second`, `exists_gradedPart_first`: the passage.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The loops at `θ` take all jumps across the circles of either family, with index zero and
multiplicity zero on `K`. -/
structure HasAllJumps (b c : Fin d → Circle → S) (K : Set S) (θ : SymmetricProductSpace S d) :
    Prop where
  /-- All jumps across the first family. -/
  first : ∀ n : Fin d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ)
    (f : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ f ∧
      IsMaslovIndex (range ∘ b) (range ∘ c) φ 0 ∧ (∀ p ∈ K, f p = 0) ∧
      ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) → HasJump f (b k) t (n k)
  /-- All jumps across the second family. -/
  second : ∀ n : Fin d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ)
    (f : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ f ∧
      IsMaslovIndex (range ∘ b) (range ∘ c) φ 0 ∧ (∀ p ∈ K, f p = 0) ∧
      ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump f (c k) t (n k)

variable {a b c : Fin d → Circle → S} {K : Set S} {x y θ v : SymmetricProductSpace S d}

/-- **Two triangles with one last corner** differ by a class of disks between their first corners,
with the differences of the indices and of the values on `K`. -/
theorem exists_class_triangle_sub_target (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (hK : ∀ p ∈ K, (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ ∀ k, p ∉ range (c k))
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c)) (hfree : HasAllJumps b c K θ)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) y θ v}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : IsTriangleMultiplicities a b c ψ₀ f₀) (hf : IsTriangleMultiplicities a b c ψ f) :
    ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (g : S → ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) φ (μ - μ₀) ∧
        IsDomain (range ∘ a) (range ∘ b) φ g ∧ ∀ p ∈ K, g p = f p - f₀ p := by
  choose t hta htb using fun k => exists_angle_notMem_two ha hc hb
    (Isotopy.crosses_swap hac) (Isotopy.crosses_swap hbc) k
  choose j₀ hj₀ using fun k => exists_hasJump_third ha hb hc hf₀ (hta k) (htb k)
  choose j hj using fun k => exists_hasJump_third ha hb hc hf (hta k) (htb k)
  obtain ⟨π₀, e, he, heμ, heK, hje⟩ := hfree.second fun k => j₀ k - j k
  have hF : IsTriangleMultiplicities a b c (spliceSecond π₀ ψ) (e + f) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
      h₁ h₂ h₃ ((he p (FloerTheory.mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf p h₁ h₂ h₃)
  obtain ⟨φ, hφ, hmult⟩ := exists_class_difference_third ha hb hc hab hbc hac hx.1 hx.2 hy.1 hy.2
    hθ.1 hθ.2 hv.1 hv.2 hμ₀
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac heμ hμ)
    hf₀ hF fun k => ⟨t k, j₀ k, hta k, htb k, by
      have h := (hje k (t k) (htb k)).add (hj k)
      rwa [sub_add_cancel] at h, hj₀ k⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, g, by simpa using hφ, hg, fun p hp => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hK p hp
  have := (hg p (FloerTheory.mem_offCurves_of_notMem h₁ h₂) _).1 (hmult p h₁ h₂ h₃)
  simpa [heK p hp] using this.symm

end Classes

/-- **Passage of gradings.**  Let the elements of two sets be joined by steps with values in a
group, where steps with one end differ by a step of the first set and a step of the second set can
be added.  Then a set closed under the steps of the first set with a grading gives one of the
second. -/
theorem exists_grading_of_steps {X Y G : Type*} [AddCommGroup G] {T : X → Y → G → Prop}
    {EX : X → X → G → Prop} {EY : Y → Y → G → Prop}
    (h₁ : ∀ x x' y g g', T x y g → T x' y g' → EX x x' (g - g'))
    (h₂ : ∀ x y y' g g', T x y g → EY y y' g' → T x y' (g + g')) {S : Set X} {N : X → G}
    (hS : ∀ x x' g, EX x x' g → x ∈ S → x' ∈ S ∧ N x - N x' = g) :
    ∃ (S' : Set Y) (N' : Y → G), (∀ y y' g, EY y y' g → y ∈ S' → y' ∈ S' ∧ N' y - N' y' = g) ∧
      ∀ x y g, T x y g → (x ∈ S ↔ y ∈ S') ∧ (x ∈ S → N x - N' y = g) := by
  classical
  let S' : Set Y := {y | ∃ p : X × G, p.1 ∈ S ∧ T p.1 y p.2}
  let N' : Y → G := fun y => if h : y ∈ S' then N h.choose.1 - h.choose.2 else 0
  have key : ∀ x y g, T x y g → x ∈ S → y ∈ S' ∧ N x - N' y = g := fun x y g hT hx => by
    have hy : y ∈ S' := ⟨(x, g), hx, hT⟩
    obtain ⟨hc, hcT⟩ := hy.choose_spec
    refine ⟨hy, ?_⟩
    have := (hS _ _ _ (h₁ _ _ _ _ _ hT hcT) hx).2
    simp only [N', dif_pos hy]
    rw [sub_sub_eq_add_sub, add_sub_right_comm, this, sub_add_cancel]
  refine ⟨S', N', fun y y' g hE hy => ?_, fun x y g hT => ⟨⟨fun hx => (key x y g hT hx).1, ?_⟩,
    fun hx => (key x y g hT hx).2⟩⟩
  · obtain ⟨⟨x, g₀⟩, hx, hT⟩ := hy
    have k₁ := key x y g₀ hT hx
    have k₂ := key x y' _ (h₂ _ _ _ _ _ hT hE) hx
    refine ⟨k₂.1, ?_⟩
    rw [← sub_sub_sub_cancel_left _ _ (N x), k₁.2, k₂.2, add_sub_cancel_left]
  · rintro ⟨⟨x', g'⟩, hx', hT'⟩
    exact (hS _ _ _ (h₁ _ _ _ _ _ hT' hT) hx').1

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n} {i j l : Fin n} {hij : i ≠ j} {hil : i ≠ l}
  {z : Finset N.Surface}

/-- Two graded parts *agree along the triangles* through `θ`: the gradings fall along a triangle by
its index and its multiplicities, and no triangle leaves the parts. -/
def AgreeAlongTriangles (θ : N.Generator j l) (P : GradedPart (N.pair i j hij) z)
    (P' : GradedPart (N.pair i l hil) z) : Prop :=
  ∀ (x : N.Generator i j) (v : N.Generator i l) (ψ : TriangleClass (torus (range ∘ N.curve i))
    (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) x.1 θ.1 v.1) (μ : ℤ)
    (f : N.Surface → ℤ),
    IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ μ →
    IsTriangleMultiplicities (N.curve i) (N.curve j) (N.curve l) ψ f →
    (x ∈ P.gens ↔ v ∈ P'.gens) ∧ (x ∈ P.gens →
      P.maslov x - P'.maslov v = μ - 2 * ∑ m, f (N.w m) ∧
        P.alexander x - P'.alexander v = ∑ p ∈ z, f p - ∑ m, f (N.w m))

/-- The differences of the two gradings along a class of index `μ` with the values `f`. -/
private def difference (N : FarFloer.Based.MultiDiagram n) (z : Finset N.Surface) (μ : ℤ)
    (f : N.Surface → ℤ) : ℤ × ℤ :=
  (μ - 2 * ∑ m, f (N.w m), ∑ p ∈ z, f p - ∑ m, f (N.w m))

/-- The differences add up. -/
private theorem difference_eq {μ ν ρ : ℤ} {f g h : N.Surface → ℤ} (hμ : ρ = μ + ν)
    (hf : ∀ p ∈ range N.w ∪ (z : Set N.Surface), h p = f p + g p) :
    difference N z ρ h = difference N z μ f + difference N z ν g := by
  have hw : ∑ m, h (N.w m) = ∑ m, f (N.w m) + ∑ m, g (N.w m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hf _ (.inl (mem_range_self m))
  have hz : ∑ p ∈ z, h p = ∑ p ∈ z, f p + ∑ p ∈ z, g p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => hf _ (.inr hp)
  simp only [difference, hμ, hw, hz, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-- A class of disks of the pair `(i, j)` with these differences. -/
private def IsStep (N : FarFloer.Based.MultiDiagram n) (z : Finset N.Surface) (i j : Fin n)
    (x y : N.Generator i j) (g : ℤ × ℤ) : Prop :=
  ∃ (φ : WhitneyClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) x.1 y.1) (μ : ℤ)
    (f : N.Surface → ℤ), IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve j) φ μ ∧
      IsDomain (range ∘ N.curve i) (range ∘ N.curve j) φ f ∧ g = difference N z μ f

/-- A class of triangles through `θ` with these differences. -/
private def IsTriangleStep (z : Finset N.Surface) (i : Fin n) (θ : N.Generator j l)
    (x : N.Generator i j) (v : N.Generator i l) (g : ℤ × ℤ) : Prop :=
  ∃ (ψ : TriangleClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
    (torus (range ∘ N.curve l)) x.1 θ.1 v.1) (μ : ℤ) (f : N.Surface → ℤ),
    IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) ψ μ ∧
    IsTriangleMultiplicities (N.curve i) (N.curve j) (N.curve l) ψ f ∧ g = difference N z μ f

/-- The gradings of a graded part along a step. -/
private theorem GradedPart.step (P : GradedPart (N.pair i j hij) z) (x y : N.Generator i j)
    (g : ℤ × ℤ) (h : IsStep N z i j x y g) (hx : x ∈ P.gens) :
    y ∈ P.gens ∧ ((P.maslov x, P.alexander x) : ℤ × ℤ) - (P.maslov y, P.alexander y) = g := by
  obtain ⟨φ, μ, f, hμ, hf, rfl⟩ := h
  obtain ⟨h₁, h₂⟩ := P.sub_eq hx hμ hf
  exact ⟨P.mem_of_class φ hx, Prod.ext h₁ h₂⟩

/-- A set with a grading in pairs of integers that passes the steps is a graded part. -/
private def gradedPartOfSteps {S : Set (N.Generator i j)} {F : N.Generator i j → ℤ × ℤ}
    (h : ∀ x y g, IsStep N z i j x y g → x ∈ S → y ∈ S ∧ F x - F y = g) :
    GradedPart (N.pair i j hij) z where
  gens := S
  maslov x := (F x).1
  alexander x := (F x).2
  mem_of_class {x y} φ hx := by
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (N.isCurveFamily_curve i) (N.isCurveFamily_curve j) (N.transverse i j hij) φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact (h x y _ ⟨φ, μ, f, hμ, hf, rfl⟩ hx).1
  sub_eq {x y φ μ f} hx hμ hf := by
    have := (h x y _ ⟨φ, μ, f, hμ, hf, rfl⟩ hx).2
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A point off all circles is off two families. -/
private theorem notMem_range {p : N.Surface} (hp : p ∉ ⋃ i, ⋃ c, range (N.curve i c)) (i : Fin n)
    (k : Fin N.d) : p ∉ range (N.curve i k) := fun h => hp (mem_iUnion₂.2 ⟨i, k, h⟩)

variable {θ : N.Generator j l} (hjl : j ≠ l)
  (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (N.curve i c))
  (hθ : HasAllJumps (N.curve j) (N.curve l) (range N.w ∪ z) θ.1)

include hz in
/-- The basepoints and the marks are off all circles. -/
private theorem off_of_mem : ∀ p ∈ range N.w ∪ (z : Set N.Surface),
    ∀ i k, p ∉ range (N.curve i k) := by
  rintro p (⟨m, rfl⟩ | hp) i k
  · exact fun h => N.w_notMem m i (mem_iUnion.2 ⟨k, h⟩)
  · exact notMem_range (hz p hp) i k

include hjl hz hθ in
/-- **Gradings pass to the pair with the third family.** -/
theorem exists_gradedPart_second (P : GradedPart (N.pair i j hij) z) :
    ∃ P' : GradedPart (N.pair i l hil) z, AgreeAlongTriangles θ P P' := by
  have ha := N.isCurveFamily_curve i
  have hb := N.isCurveFamily_curve j
  have hc := N.isCurveFamily_curve l
  have hab := N.transverse i j hij
  have hbc := N.transverse j l hjl
  have hac := N.transverse i l hil
  have hoff := off_of_mem hz
  have h₁ : ∀ x x' v g g', IsTriangleStep z i θ x v g → IsTriangleStep z i θ x' v g' →
      IsStep N z i j x x' (g - g') := by
    rintro x x' v _ _ ⟨ψ, μ, f, hμ, hf, rfl⟩ ⟨ψ₀, μ₀, f₀, hμ₀, hf₀, rfl⟩
    obtain ⟨φ, g, hφ, hg, hgK⟩ := exists_class_triangle_sub_target ha hb hc hab hbc hac
      (fun p hp => ⟨hoff p hp i, hoff p hp j, hoff p hp l⟩) x.2 x'.2 θ.2 v.2 hθ hμ₀ hμ hf₀ hf
    refine ⟨φ, _, g, hφ, hg, sub_eq_of_eq_add (difference_eq (by ring) fun p hp => ?_)⟩
    rw [hgK p hp]
    ring
  have h₂ : ∀ x v v' g g', IsTriangleStep z i θ x v g → IsStep N z i l v v' g' →
      IsTriangleStep z i θ x v' (g + g') := by
    rintro x v v' _ _ ⟨ψ, μ, f, hμ, hf, rfl⟩ ⟨φ, ν, g, hν, hg, rfl⟩
    exact ⟨spliceThird ψ φ, _, f + g,
      Polygon.isTriangleIndex_spliceThird ha hb hc hab hbc hac hμ hν, fun p h₁ h₂ h₃ =>
        isTriangleMultiplicity_spliceThird (a := range ∘ N.curve i) (b := range ∘ N.curve j)
          (c := range ∘ N.curve l) h₁ h₂ h₃ (hf p h₁ h₂ h₃)
          ((hg p (FloerTheory.mem_offCurves_of_notMem h₁ h₃) _).2 rfl),
      (difference_eq rfl fun _ _ => rfl).symm⟩
  obtain ⟨S', F, hF, hT⟩ := exists_grading_of_steps h₁ h₂ P.step
  exact ⟨gradedPartOfSteps hF, fun x v ψ μ f hμ hf =>
    have h := hT x v _ ⟨ψ, μ, f, hμ, hf, rfl⟩
    ⟨h.1, fun hx => ⟨congrArg Prod.fst (h.2 hx), congrArg Prod.snd (h.2 hx)⟩⟩⟩

include hjl hz hθ in
/-- **Gradings pass back to the pair with the second family.** -/
theorem exists_gradedPart_first (P' : GradedPart (N.pair i l hil) z) :
    ∃ P : GradedPart (N.pair i j hij) z, AgreeAlongTriangles θ P P' := by
  have ha := N.isCurveFamily_curve i
  have hb := N.isCurveFamily_curve j
  have hc := N.isCurveFamily_curve l
  have hab := N.transverse i j hij
  have hbc := N.transverse j l hjl
  have hac := N.transverse i l hil
  have hoff := off_of_mem hz
  have hneg : ∀ (μ : ℤ) (f : N.Surface → ℤ), difference N z (-μ) (-f) = -difference N z μ f :=
    fun μ f => eq_neg_of_add_eq_zero_left <| (difference_eq (z := z) (ρ := 0) (h := 0)
      (neg_add_cancel μ).symm fun p _ => (neg_add_cancel (f p)).symm).symm.trans (by
        simp [difference])
  have h₁ : ∀ v v' x g g', IsTriangleStep z i θ x v (-g) → IsTriangleStep z i θ x v' (-g') →
      IsStep N z i l v v' (g - g') := by
    rintro v v' x g g' ⟨ψ₀, μ₀, f₀, hμ₀, hf₀, h₀⟩ ⟨ψ, μ, f, hμ, hf, h⟩
    obtain ⟨φ, e, hφ, he, heK⟩ := FloerTheory.exists_class_triangle_sub_source ha hb hc hab hbc hac
      (fun p hp => ⟨hoff p hp i, hoff p hp j, hoff p hp l⟩) x.2 θ.2 v.2 v'.2 hθ.first hμ₀ hμ hf₀ hf
    refine ⟨φ, _, e, hφ, he, ?_⟩
    rw [← neg_sub_neg, h, h₀]
    refine sub_eq_of_eq_add (difference_eq (by ring) fun p hp => ?_)
    rw [heK p hp]
    ring
  have h₂ : ∀ v x x' g g', IsTriangleStep z i θ x v (-g) → IsStep N z i j x x' g' →
      IsTriangleStep z i θ x' v (-(g + g')) := by
    rintro v x x' g _ ⟨ψ, μ, f, hμ, hf, h⟩ ⟨φ, ν, e, hν, he, rfl⟩
    obtain ⟨φ', hν', he'⟩ := FloerTheory.exists_reversed ha hb hab x.2 x'.2 hν he
    refine ⟨spliceFirst φ' ψ, _, -e + f,
      Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hν' hμ, fun p h₁ h₂ h₃ =>
        isTriangleMultiplicity_spliceFirst (a := range ∘ N.curve i) (b := range ∘ N.curve j)
          (c := range ∘ N.curve l) h₁ h₂ h₃
          ((he' p (FloerTheory.mem_offCurves_of_notMem h₁ h₂) _).2 rfl) (hf p h₁ h₂ h₃), ?_⟩
    rw [neg_add_rev, h, ← hneg]
    exact (difference_eq rfl fun _ _ => rfl).symm
  obtain ⟨S', F, hF, hT⟩ := exists_grading_of_steps
    (T := fun v x g => IsTriangleStep z i θ x v (-g)) h₁ h₂ P'.step
  refine ⟨gradedPartOfSteps hF, fun x v ψ μ f hμ hf => ?_⟩
  have h := hT v x _ ⟨ψ, μ, f, hμ, hf, neg_neg _⟩
  refine ⟨h.1.symm, fun hx => ?_⟩
  have h' := h.2 (h.1.2 hx)
  rw [← neg_sub, neg_inj] at h'
  exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩

end ComparisonTheorems.HatHomology

end
