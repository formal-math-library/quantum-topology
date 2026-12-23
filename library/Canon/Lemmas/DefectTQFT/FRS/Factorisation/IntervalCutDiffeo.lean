/-
Two world sheets cut along the same interval are diffeomorphic over the pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutIso
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces

/-!
# The identification of two sheets cut along an interval

## Main results

* `DefectTQFT.FRS.IntervalCut.exists_diffeomorph`: an orientation preserving diffeomorphism of the
  two cut sheets that respects the rest and the half-discs.
-/

open CategoryTheory Set Function
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

/-- Two sheets cut along the same interval are identified by an orientation preserving
diffeomorphism that respects the rest and the half-discs. -/
theorem IntervalCut.exists_diffeomorph (hf : IsIntervalCollar X f ε M N)
    (Y Y' : IntervalCut X f ε M N U U' ψ ψ') :
    ∃ G : Y.sheet.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y'.sheet.carrier,
      Y.sheet.orientation.Preserves Y'.sheet.orientation G ∧
        (∀ x ∉ f '' chord, G (Y.rest x) = Y'.rest x) ∧
        ∀ b, ∀ p ∈ discCap ε b, G (Y.cap b p) = Y'.cap b p := by
  classical
  -- the map of points
  let P := {x // x ∉ f '' chord} ⊕ Σ b, {p // p ∈ discCap ε b}
  let q : ∀ Y : IntervalCut X f ε M N U U' ψ ψ', P → Y.sheet.carrier := fun Y =>
    Sum.elim (fun x => Y.rest x.1) fun z => Y.cap z.1 z.2.1
  have hsurj : ∀ Y : IntervalCut X f ε M N U U' ψ ψ', Surjective (q Y) := fun Y y => by
    rcases Y.cover y with ⟨x, hx, e⟩ | ⟨b, p, hp, e⟩
    exacts [⟨Sum.inl ⟨x, hx⟩, e⟩, ⟨Sum.inr ⟨b, p, hp⟩, e⟩]
  have hk : ∀ a c, q Y a = q Y c ↔ q Y' a = q Y' c := by
    rintro (⟨x, hx⟩ | ⟨b, p, hp⟩) (⟨x', hx'⟩ | ⟨b', p', hp'⟩)
    · exact (Y.rest_injOn.eq_iff hx hx').trans (Y'.rest_injOn.eq_iff hx hx').symm
    · exact (Y.overlap x hx b' p' hp').trans (Y'.overlap x hx b' p' hp').symm
    · exact eq_comm.trans (((Y.overlap x' hx' b p hp).trans
        (Y'.overlap x' hx' b p hp).symm).trans eq_comm)
    · constructor <;> intro e
      · obtain ⟨rfl, rfl⟩ := Y.cap_injective b b' p p' hp hp' e
        rfl
      · obtain ⟨rfl, rfl⟩ := Y'.cap_injective b b' p p' hp hp' e
        rfl
  let g : Y.sheet.carrier → Y'.sheet.carrier := fun y => q Y' (surjInv (hsurj Y) y)
  have hgq : ∀ a, g (q Y a) = q Y' a := fun a => (hk _ _).1 (surjInv_eq (hsurj Y) (q Y a))
  have hrest : ∀ x ∉ f '' chord, g (Y.rest x) = Y'.rest x := fun x hx => hgq (Sum.inl ⟨x, hx⟩)
  have hcap : ∀ b, ∀ p ∈ discCap ε b, g (Y.cap b p) = Y'.cap b p :=
    fun b p hp => hgq (Sum.inr ⟨b, p, hp⟩)
  have hbij : Bijective g := by
    refine ⟨fun y₁ y₂ e => ?_, fun z => ?_⟩
    · obtain ⟨a₁, rfl⟩ := hsurj Y y₁
      obtain ⟨a₂, rfl⟩ := hsurj Y y₂
      rw [hgq, hgq] at e
      exact (hk _ _).2 e
    · obtain ⟨a, rfl⟩ := hsurj Y' z
      exact ⟨q Y a, hgq a⟩
  -- near the points of the pieces it is the map between the pieces
  have hnr : ∀ x ∉ f '' chord, g ∘ Y.rest =ᶠ[𝓝 x] Y'.rest := fun x hx =>
    Filter.mem_of_superset (hf.isClosed_interval.isOpen_compl.mem_nhds hx) hrest
  have hnc : ∀ b, ∀ p ∈ discCap ε b,
      g ∘ Y.cap b ∘ flatCoord =ᶠ[𝓝 (flatPt p)] Y'.cap b ∘ flatCoord := fun b p hp =>
    (eventually_mem_discCap b hp).mono fun y hy => hcap b _ hy
  have hsp : ∀ b, ∀ p ∈ discCap ε b, (Y.cap b ∘ flatCoord) (flatPt p) = Y.cap b p :=
    fun b p hp => congrArg (Y.cap b) (flatCoord_flatPt hp.1)
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g := fun y => by
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (Y.isLocalDiffeomorphAt_rest hf hx) (Y'.isLocalDiffeomorphAt_rest hf hx) (hnr x hx)
    · exact hsp b p hp ▸ Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (Y.isLocalDiffeomorphAt_cap b hp) (Y'.isLocalDiffeomorphAt_cap b hp) (hnc b p hp)
  have hd : ∀ y, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) g y := fun y =>
    (hloc y).mdifferentiableAt (by simp)
  have hdcap : ∀ b, ∀ p ∈ discCap ε b, ∀ v : ℝ × ℝ,
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) g (Y.cap b p)
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (discCap ε b) p v) :
          EuclideanSpace ℝ (Fin 2)) =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y'.cap b) (discCap ε b) p v := fun b p hp v => by
    have hO : IsOpen {q : ℝ × ℝ | -ε < side b * q.2} := isOpen_lt continuous_const (by fun_prop)
    obtain ⟨a, ha⟩ : ∃ a : TangentSpace (𝓡∂ 2) (flatPt p), flatDeriv a = v :=
      ⟨_, flatDeriv_mfderivWithin hp.1 hO hp.2 v⟩
    rw [← ha, ← Y.mfderiv_cap b hp a, ← Y'.mfderiv_cap b hp a]
    exact mfderiv_comp_eq_of_eventuallyEq (hsp b p hp)
      ((Y.isLocalDiffeomorphAt_cap b hp).mdifferentiableAt (by simp)) (hd _) (hnc b p hp) a
  have hpres : Y.sheet.orientation.Preserves Y'.sheet.orientation g := fun y => by
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · exact Manifold.Orientation.PreservesAt.of_comp_right (Y.rest_smooth x hx).2.1
        ((Y'.rest_smooth x hx).2.1.congr_of_eventuallyEq (hnr x hx).symm) (hd _)
        ((Y.rest_smooth x hx).1.mdifferentiableAt (by simp))
    · refine preservesAt_of_isPositivePair
        ((Y.cap_positive b p hp).2 (0, 1) (1, 0) (by norm_num)) ?_
      have h' := (Y'.cap_positive b p hp).2 (0, 1) (1, 0) (by norm_num)
      rw [← hcap b p hp] at h'
      convert h' using 1
      exacts [hdcap b p hp _, hdcap b p hp _]
  exact ⟨hloc.diffeomorphOfBijective hbij, hpres, hrest, hcap⟩

end DefectTQFT.FRS

end
