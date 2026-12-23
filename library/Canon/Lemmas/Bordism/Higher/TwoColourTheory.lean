import Canon.Bordism.Higher.ClosedOneMorphism
import Canon.Lemmas.Bordism.Higher.ClosedFibreBetween
import Canon.Lemmas.Bordism.Higher.ColourTheory

/-!
# Connected closed manifolds have one colour

A 1-morphism that is a connected closed manifold has one colour, so the theory that records where
both colours occur sends it to an invertible 1-morphism.

## Main results

* `HigherBord.label_eq_of_isClosedOneMorphism`: the colour is constant.
* `HigherBord.isInvertible_colours_of_connected`: the value is invertible.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat
open scoped Manifold ContDiff

namespace HigherBord

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Bool → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The colours of a connected closed manifold as a 1-morphism are all the same. -/
theorem label_eq_of_isClosedOneMorphism {k : ℕ}
    (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
    (M : Unoriented.BordismB.ClosedManifold k) [PreconnectedSpace M.carrier]
    (hp : PBordStrGamma.IsClosedOneMorphism p M) :
    ∀ z ∈ p.1.2 0, ∀ z' ∈ p.1.2 0, z.2.proj = z'.2.proj := by
  obtain ⟨⟨j, r', j', hsm, -, -, hjj', hrange⟩, hbetween⟩ := hp
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  have hv : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := fun s => Subsingleton.elim _ _
  have hsupp : GraphInf.support F E (p.1.2 0) = Total.toInf '' σ.M := by
    rw [← hG]
    exact σ.image_graphInf
  let pr : TotalInf (1 + 1) 0 → Total r (1 + 1) 0 := fun y => (fun i => y.1 i, y.2)
  have hpr : ∀ x : Total r (1 + 1) 0, pr (Total.toInf x) = x := fun x =>
    Prod.ext (funext fun i => by simp [pr, Total.toInf, extendZero]) rfl
  have hin : ∀ y, j y ∈ Total.toInf '' σ.M := fun y => by
    rw [← hsupp]
    have h := Set.mem_range_self (f := j) y
    rw [hrange] at h
    exact h.1
  have hmem : ∀ y, pr (j y) ∈ σ.M := fun y => by
    obtain ⟨x, hx, he⟩ := hin y
    rw [← he, hpr]
    exact hx
  have hj : Continuous j := by
    have he : j = fun y => Total.toInf ((j' y).1, (j' y).2, ExtSimplex.vertex 0) := funext hjj'
    rw [he]
    refine Continuous.prodMk (continuous_pi fun i => ?_)
      ((continuous_snd.comp hsm.continuous).prodMk continuous_const)
    by_cases hi : i < r'
    · simp only [Total.toInf, extendZero, hi, dite_true]
      exact (continuous_apply (⟨i, hi⟩ : Fin r')).comp (continuous_fst.comp hsm.continuous)
    · simpa [extendZero, hi] using continuous_const
  let ψ : M.carrier → Bool := fun y => σ.base ⟨pr (j y), hmem y⟩
  have hψ : Continuous ψ := by
    refine σ.continuous_base.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_pi fun i : Fin r => continuous_apply (i : ℕ)).comp continuous_fst).prodMk
      continuous_snd |>.comp hj
  have key : ∀ z ∈ p.1.2 0, ∃ y, ψ y = z.2.proj := by
    intro z hz
    rw [← hG] at hz
    obtain ⟨q, rfl⟩ := hz
    let U : Set Bool := {σ.base ⟨q.1.1, q.2.1⟩}
    let τ := σ.labelPart (isClopen_discrete U)
    rcases τ.eq_empty_or_image_upperCoords_eq 1
        (fun x hx => by
          have hb := τ.subset_box x hx 1
          exact ⟨0, hb.1.le, hb.2.le⟩)
        (fun x hx i' hi' => by
          obtain rfl : i' = 0 := Fin.ext (Nat.lt_one_iff.1 hi')
          have h := hbetween (Total.toInf x) (hsupp ▸ ⟨x, hx.1, rfl⟩)
          rw [show τ.I 0 = p.1.1 0 from congrFun hI 0, hv x.2.2]
          exact ⟨h.1.le, h.2.le⟩) with h | h
    · exact ((h ▸ (⟨q.2.1, rfl⟩ : q.1.1 ∈ τ.M) : q.1.1 ∈ (∅ : Set _))).elim
    · let w : (Fin (1 + 1) → ℝ) × ExtSimplex 0 :=
        (fun i => ((τ.I i).a 0 (ExtSimplex.vertex 0) +
          (τ.I i).b (Fin.last _) (ExtSimplex.vertex 0)) / 2, ExtSimplex.vertex 0)
      have hw : w ∈ boxFamily τ.I := fun i => by
        have h1 := (τ.I i).lt 0 (ExtSimplex.vertex 0)
        have h2 := (τ.I i).b_mono 0 (Fin.last _) (Fin.zero_le _) (ExtSimplex.vertex 0)
        constructor <;> dsimp only [w] <;> linarith
      obtain ⟨x, hx, hxw⟩ := h.superset ⟨w, hw, rfl⟩
      have hx1 : x.2.1 1 = w.1 1 := congrFun (congrArg Prod.fst hxw) ⟨1, le_rfl⟩
      have hr' : Total.toInf x ∈ Set.range j := by
        rw [hrange]
        refine ⟨show Total.toInf x ∈ GraphInf.support F E (p.1.2 0) from hsupp ▸ ⟨x, hx.1, rfl⟩, ?_⟩
        refine hx1.trans ?_
        show ((τ.I 1).a 0 _ + (τ.I 1).b 0 _) / 2 = ((p.1.1 1).a 0 _ + (p.1.1 1).b 0 _) / 2
        rw [show τ.I 1 = p.1.1 1 from congrFun hI 1]
      obtain ⟨y, hy⟩ := hr'
      refine ⟨y, ?_⟩
      have : pr (j y) = x := by rw [hy, hpr]
      exact (congrArg σ.base (Subtype.ext this)).trans hx.2
  intro z hz z' hz'
  obtain ⟨y, hy⟩ := key z hz
  obtain ⟨y', hy'⟩ := key z' hz'
  rw [← hy, ← hy']
  exact PreconnectedSpace.constant inferInstance hψ

/-- A connected closed manifold does not have both colours, so its value is invertible. -/
theorem isInvertible_colours_of_connected {k : ℕ}
    (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
    (M : Unoriented.BordismB.ClosedManifold k) [PreconnectedSpace M.carrier]
    (hp : PBordStrGamma.IsClosedOneMorphism p M) :
    IsInvertible twoColourLine (StableStrTuple.colours Set.univ p) := by
  by_cases h : ∃ z ∈ p.1.2 0, z.2.proj = true
  · obtain ⟨z, hz, hzt⟩ := h
    refine isInvertible_colours p (Set.mem_univ false) fun z' hz' he => ?_
    have := label_eq_of_isClosedOneMorphism p M hp z hz z' hz'
    rw [hzt, he] at this
    exact Bool.noConfusion this
  · exact isInvertible_colours p (Set.mem_univ true) fun z hz he => h ⟨z, hz, he⟩

end HigherBord
