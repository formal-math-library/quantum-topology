/-
Triangle maps with extra exponents and their non-zero entries.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.LINK.SquareTransfer
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity

/-!
# Triangle maps with extra exponents

Discs and triangles of nearly symmetric structures are non-negative at every point off the
circles, so what makes the triangle map a chain map at some points makes it one at any others.
Where the rigid triangles that avoid the basepoints are odd in number, the entry of the map with
exponents at points that include the basepoints is not zero.  So such triangles through one
generator of a translate make the diagonal of the square split along it.

## Main results

* `FloerAnalysis.Link.triangleEnds_of_positive`: the facts at any points.
* `FloerAnalysis.Link.triangleMap_apply_ne_zero_of_odd`: a non-zero entry.
* `FloerAnalysis.Link.splitsAlong_of_odd_triangles`: the splitting.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {n l : ℕ} {M : MultiDiagram n} (Δ : MultiAnalyticData M) {i j k : Fin n}
  {Jij Jjk Jik : ℝ → ∀ p : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p}
  {K : ℂ → ∀ p : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) p}
  {T : ℝ} {W : Fin l → M.Surface}

/-- **The facts at any points.**  For paths and a family of the data the facts that make the
triangle map a chain map at some points hold at all points off the circles. -/
theorem triangleEnds_of_positive {l₀ : ℕ} {W₀ : Fin l₀ → M.Surface} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (p₁ : (Δ.pairData i j hij).IsPath Jij) (p₂ : (Δ.pairData j k hjk).IsPath Jjk)
    (p₃ : (Δ.pairData i k hik).IsPath Jik)
    (hK : IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjk Jik T K)
    (hW : ∀ a c, W a ∉ range (M.curve i c) ∧ W a ∉ range (M.curve j c) ∧ W a ∉ range (M.curve k c))
    (h : MinusTriangle.Ends (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k)
      Jij Jjk Jik K W₀) :
    MinusTriangle.Ends (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k)
      Jij Jjk Jik K W := by
  have hoff : ∀ a, W a ∉ circleSet (M.curve i) ∧ W a ∉ circleSet (M.curve j) ∧
      W a ∉ circleSet (M.curve k) := fun a => by
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩ <;> obtain ⟨c, hc⟩ := mem_iUnion.1 hm
    exacts [(hW a c).1 hc, (hW a c).2.1 hc, (hW a c).2.2 hc]
  refine { h with
    nonneg_ab := fun x x' φ _ hne a m hm => ?_
    nonneg_bc := fun y y' φ _ hne a m hm => ?_
    nonneg_ac := fun v v' φ _ hne a m hm => ?_
    nonneg := fun x y v ψ _ hne a m hm => ?_ }
  · obtain ⟨-, u, hu, rfl⟩ := hne
    exact GLUA.isClassMultiplicity_nonneg (Δ.pairData i j hij).toNearlySymmetricData p₁ hu
      (fun hm' => hm'.elim (hoff a).1 (hoff a).2.1) hm
  · obtain ⟨-, u, hu, rfl⟩ := hne
    exact GLUA.isClassMultiplicity_nonneg (Δ.pairData j k hjk).toNearlySymmetricData p₂ hu
      (fun hm' => hm'.elim (hoff a).2.1 (hoff a).2.2) hm
  · obtain ⟨-, u, hu, rfl⟩ := hne
    exact GLUA.isClassMultiplicity_nonneg (Δ.pairData i k hik).toNearlySymmetricData p₃ hu
      (fun hm' => hm'.elim (hoff a).1 (hoff a).2.2) hm
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨f, -, hf0, hf⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hK hu
    rw [(hf _ (hoff a).1 (hoff a).2.1 (hoff a).2.2 m).1 hm]
    exact hf0 _ ⟨⟨trivial, fun h' => h'.elim (hoff a).1 (hoff a).2.1⟩, (hoff a).2.2⟩

/-- **An odd count gives a non-zero entry** at exponents that include the basepoints. -/
theorem triangleMap_apply_ne_zero_of_odd
    (hW : ∀ a c, W a ∉ range (M.curve i c) ∧ W a ∉ range (M.curve j c) ∧ W a ∉ range (M.curve k c))
    (hWw : ∀ m, ∃ a, W a = M.w m) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hE : MinusTriangle.Ends (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k)
      Jij Jjk Jik K W)
    (x : M.Generator i j) (y : M.Generator j k) (v : M.Generator i k)
    (hodd : Odd (rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k) M.w K
      x.1 y.1 v.1).ncard) :
    MinusTriangle.map (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k) W K
      (Finsupp.single x 1) (Finsupp.single y 1) v ≠ 0 := by
  classical
  have := hE.finite_ac
  have := hE.triangles x y v
  have := Fintype.ofFinite (MinusTriangle.RigidTriangles (range ∘ M.curve i) (range ∘ M.curve j)
    (range ∘ M.curve k) K x.1 y.1 v.1)
  let Ψ := TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
    (torus (range ∘ M.curve k)) x.1 y.1 v.1
  have hu : ∀ (ψ : Ψ) a, ∃! m, IsTriangleMultiplicity (W a) ψ m := fun ψ a =>
    existsUnique_isTriangleMultiplicity (fun c => (hW a c).1) (fun c => (hW a c).2.1)
      (fun c => (hW a c).2.2) ψ
  choose m hm huniq using hu
  have hidx : ∀ (ψ : Ψ),
      IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k) ψ 0 →
      ∀ μ, IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k) ψ μ ↔
        μ = 0 := fun ψ h0 μ =>
    ⟨fun h => (Polygon.existsUnique_isTriangleIndex (M.isCurveFamily_curve i)
      (M.isCurveFamily_curve j) (M.isCurveFamily_curve k) (M.transverse i j hij)
      (M.transverse j k hjk) (M.transverse i k hik) ψ).unique h h0, fun h => h ▸ h0⟩
  let e : Ψ → Fin l →₀ ℕ := fun ψ => Finsupp.equivFunOnFinite.symm fun a => (m ψ a).toNat
  have hpos : ∀ (ψ : Ψ),
      IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin M.d → ℂ) K ψ).Nonempty → ∀ a, 0 ≤ m ψ a :=
    fun ψ h0 hne a => hE.nonneg x y v ψ h0 hne a _ (hm ψ a)
  rw [MinusTriangle.map_single_eq_sum e fun ψ h0 hne => ⟨hidx ψ h0, fun a r => by
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, Int.toNat_of_nonneg (hpos ψ h0 hne a)]
    exact ⟨fun hr => huniq ψ a r hr, fun hr => hr ▸ hm ψ a⟩⟩]
  refine sum_monomial_ne_zero (fun t : MinusTriangle.RigidTriangles (range ∘ M.curve i)
      (range ∘ M.curve j) (range ∘ M.curve k) K x.1 y.1 v.1 => e t.1.1)
    (fun t => IsWFreeTriangle M.w t.1.1) (fun q => ∀ a, (∃ r, W a = M.w r) → q a = 0)
    (fun t => ⟨fun hfree a ⟨r, hr⟩ => ?_, fun hq r s => ?_⟩) ?_
  · show (m t.1.1 a).toNat = 0
    rw [← huniq t.1.1 a 0 (hr ▸ (hfree r 0).2 rfl)]
    rfl
  · obtain ⟨a, ha⟩ := hWw r
    have h0 : (m t.1.1 a).toNat = 0 := hq a ⟨r, ha⟩
    have h1 : m t.1.1 a = 0 := le_antisymm (Int.toNat_eq_zero.1 h0)
      (hpos t.1.1 t.1.2 ⟨t.2.1, t.2.2⟩ a)
    rw [← ha]
    refine ⟨fun hs => (huniq t.1.1 a s hs).trans h1, fun hs => ?_⟩
    exact (hs.trans h1.symm) ▸ hm t.1.1 a
  · have hbij : Nat.card {t : MinusTriangle.RigidTriangles (range ∘ M.curve i) (range ∘ M.curve j)
        (range ∘ M.curve k) K x.1 y.1 v.1 // IsWFreeTriangle M.w t.1.1} =
        (rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k) M.w K
          x.1 y.1 v.1).ncard := by
      rw [← Nat.card_coe_set_eq]
      refine Nat.card_congr (Equiv.ofBijective (fun t => ⟨t.1.2.1, t.1.1.1, t.2,
        hidx t.1.1.1 t.1.1.2, t.1.2.2⟩) ⟨?_, ?_⟩)
      · rintro ⟨⟨⟨ψ, h0⟩, u, hu⟩, h⟩ ⟨⟨⟨ψ', h0'⟩, u', hu'⟩, h'⟩ he
        obtain rfl : u = u' := congrArg Subtype.val he
        obtain ⟨_, e₁, -⟩ := id hu
        obtain ⟨_, e₂, -⟩ := id hu'
        obtain rfl : ψ = ψ' := e₁.symm.trans e₂
        rfl
      · rintro ⟨u, ψ, hψ, hμ, hu⟩
        exact ⟨⟨⟨⟨ψ, (hμ 0).2 rfl⟩, ⟨u, hu⟩⟩, hψ⟩, rfl⟩
    rw [hbij]
    exact ZMod.natCast_ne_zero_iff_odd.2 hodd

/-- **The splitting along a translate** from odd counts of rigid triangles through `θ`. -/
theorem splitsAlong_of_odd_triangles (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hW : ∀ a c, W a ∉ range (M.curve i c) ∧ W a ∉ range (M.curve j c) ∧ W a ∉ range (M.curve k c))
    (hWw : ∀ m, ∃ a, W a = M.w m)
    (hE : MinusTriangle.Ends (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve k)
      Jij Jjk Jik K W)
    (hSij : SquareFacts (M.pair i j hij) Jij) (hSjk : SquareFacts (M.pair j k hjk) Jjk)
    (hSik : SquareFacts (M.pair i k hik) Jik) (θ : M.Generator j k)
    (t : M.Generator i j → M.Generator i k)
    (hodd : ∀ x : M.Generator i j, Odd (rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve k) M.w K x.1 θ.1 (t x).1).ncard) :
    SplitsAlong (circleSet (M.curve i)) (circleSet (M.curve k)) W
      (squareScalar (M.pair i j hij) Jij W) :=
  splitsAlong_of_triangles M hij hjk hik hW hE hSij hSjk hSik θ t fun x =>
    triangleMap_apply_ne_zero_of_odd hW hWw hij hjk hik hE x θ (t x) (hodd x)

end FloerAnalysis.Link
