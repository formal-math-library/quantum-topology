/-
Bands of a surface with punctures on their cores.
-/
import Canon.HomologyTheories.Proofs.Surface.Bands
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bands of a punctured surface

A point of the core of a band cuts the band into two bands of the surface without that point, and
the complement of the cores stays as it was.  As a connected surface is homogeneous for finite
sets, if such a surface without one point has bands, at least one of them, then so has the
complement of each non-empty finite set in it.

## Main results

* `HomologyTheories.exists_bands_compl_singleton`: one point of a core is taken away.
* `HomologyTheories.hasBands_compl_finite`: a finite set of points is taken away.
-/

universe u

open Set Topology Function

namespace HomologyTheories

/-- The part of a band over the range of an open embedding `σ` of the line, where this range is
a closed set of the line without `0`, is a band of the space without `b (0, 0)`, and its core is
the trace of the core of `b` over the closed set. -/
private theorem exists_halfBand {X : Type*} [TopologicalSpace X] [T1Space X] {b : ℝ × ℝ → X}
    (hb : IsOpenEmbedding b) (hc : IsClosed (b '' (univ ×ˢ {0}))) {σ : ℝ → ℝ}
    (hσ : IsOpenEmbedding σ) {T : Set ℝ} (hT : IsClosed T) (hr : range σ = T \ {0}) :
    ∃ γ : ℝ × ℝ → ↥({b (0, 0)}ᶜ : Set X), IsOpenEmbedding γ ∧
      Subtype.val '' range γ = b '' ((T \ {0}) ×ˢ univ) ∧ IsClosed (γ '' (univ ×ˢ {0})) ∧
      γ '' (univ ×ˢ {0}) = Subtype.val ⁻¹' (b '' (T ×ˢ {0})) := by
  have hne : ∀ x : ℝ × ℝ, b (Prod.map σ id x) ≠ b (0, 0) := fun x h =>
    (hr.le ⟨x.1, rfl⟩).2 (congrArg Prod.fst (hb.injective h))
  let γ : ℝ × ℝ → ↥({b (0, 0)}ᶜ : Set X) := fun x => ⟨b (Prod.map σ id x), hne x⟩
  have hcore : γ '' (univ ×ˢ {0}) = Subtype.val ⁻¹' (b '' (T ×ˢ {0})) := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨t, r⟩, ⟨-, hr0⟩, h⟩
      exact ⟨(σ t, r), ⟨(hr.le ⟨t, rfl⟩).1, hr0⟩, congrArg Subtype.val h⟩
    · rintro ⟨⟨t, r⟩, ⟨ht, hr0⟩, rfl⟩
      obtain rfl : r = 0 := hr0
      obtain ⟨t', rfl⟩ := hr.ge ⟨ht, fun h : t = 0 => hx (by rw [h]; rfl)⟩
      exact ⟨(t', 0), mk_mem_prod (mem_univ t') (mem_singleton 0), rfl⟩
  -- the core is a closed line
  have hline : IsClosedEmbedding fun t : ℝ => b (t, 0) :=
    ⟨hb.isEmbedding.comp (isEmbedding_prodMkLeft 0), by convert hc using 1; ext x; simp⟩
  refine ⟨γ, .of_comp γ isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    (hb.comp (hσ.prodMap .id)), ?_, ?_, hcore⟩
  · rw [← range_comp, show Subtype.val ∘ γ = b ∘ Prod.map σ id from rfl, range_comp, range_prodMap,
      hr, range_id]
  · rw [hcore, show b '' (T ×ˢ {0}) = (fun t : ℝ => b (t, 0)) '' T by
      rw [prod_singleton, image_image]]
    exact (hline.isClosedMap T hT).preimage continuous_subtype_val

/-- Bands in a space, with closed cores and disks as complement of the cores, give bands in the
space without the point `β 0 (0, 0)`, one more of them: the band through this point is cut at it
into two. -/
theorem exists_bands_compl_singleton {X : Type*} [TopologicalSpace X] [T1Space X] {k : ℕ}
    {β : Fin (k + 1) → ℝ × ℝ → X} (hβ : ∀ i, IsOpenEmbedding (β i))
    (hd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hc : ∀ i, IsClosed (β i '' (univ ×ˢ {0}))) {m : ℕ}
    (e : ↥(⋃ i, β i '' (univ ×ˢ {0}))ᶜ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2)) :
    ∃ γ : Fin (k + 2) → ℝ × ℝ → ↥({β 0 (0, 0)}ᶜ : Set X), (∀ i, IsOpenEmbedding (γ i)) ∧
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (∀ i, IsClosed (γ i '' (univ ×ˢ {0}))) ∧
      Nonempty (↥(⋃ i, γ i '' (univ ×ˢ {0}))ᶜ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨γp, hp, hpr, hpc, hpT⟩ := exists_halfBand (hβ 0) (hc 0) Real.isOpenEmbedding_exp
    isClosed_Ici (Real.range_exp.trans Ici_sdiff_left.symm)
  obtain ⟨γm, hm, hmr, hmc, hmT⟩ := exists_halfBand (hβ 0) (hc 0)
    ((Homeomorph.neg ℝ).isOpenEmbedding.comp Real.isOpenEmbedding_exp) (isClosed_Iic (a := 0))
    (by rw [range_comp, Real.range_exp, Iic_sdiff_right]; simp)
  have hne : ∀ (l : Fin k) x, β l.succ x ≠ β 0 (0, 0) := fun l x h =>
    Set.disjoint_left.1 (hd (Fin.succ_ne_zero l)) ⟨x, h⟩ ⟨(0, 0), rfl⟩
  let γr : Fin k → ℝ × ℝ → ↥({β 0 (0, 0)}ᶜ : Set X) := fun l x => ⟨β l.succ x, hne l x⟩
  have hrT : ∀ l, γr l '' (univ ×ˢ {0}) = Subtype.val ⁻¹' (β l.succ '' (univ ×ˢ {0})) := fun l => by
    ext x
    simp [γr, Subtype.ext_iff]
  have hrr : ∀ l, Subtype.val '' range (γr l) = range (β l.succ) := fun l =>
    (range_comp _ _).symm
  let γ : Fin (k + 2) → ℝ × ℝ → ↥({β 0 (0, 0)}ᶜ : Set X) := Fin.cons γp (Fin.cons γm γr)
  refine ⟨γ, Fin.cases hp (Fin.cases hm fun l => .of_comp (γr l)
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal (hβ l.succ)), fun i j hij => ?_,
    Fin.cases hpc (Fin.cases hmc fun l => ((hrT l).symm ▸ (hc _).preimage continuous_subtype_val :
      IsClosed (γr l '' (univ ×ˢ {0})))), ?_⟩
  · -- the half bands lie in the old band on either side of the point, the others are unchanged
    have hpm : Disjoint (β 0 '' ((Ici (0 : ℝ) \ {0}) ×ˢ univ))
        (β 0 '' ((Iic (0 : ℝ) \ {0}) ×ˢ univ)) := by
      rw [disjoint_image_iff (hβ 0).injective, Ici_sdiff_left, Iic_sdiff_right, disjoint_prod]
      exact Or.inl (disjoint_left.2 fun t (h : 0 < t) (h' : t < 0) => lt_asymm h h')
    have hz : ∀ (S : Set (ℝ × ℝ)) (l : Fin k), Disjoint (β 0 '' S) (range (β l.succ)) :=
      fun S l => (hd (Fin.succ_ne_zero l).symm).mono_left (image_subset_range _ _)
    refine (disjoint_image_iff Subtype.val_injective).1 ?_
    revert hij
    refine Fin.cases (Fin.cases ?_ (Fin.cases ?_ fun c => ?_) j)
      (Fin.cases (Fin.cases ?_ (Fin.cases ?_ fun c => ?_) j)
        fun a => Fin.cases ?_ (Fin.cases ?_ fun c => ?_) j) i
    all_goals
      intro hij
      simp only [γ, Fin.cons_zero, Fin.cons_succ, hpr, hmr, hrr, ne_eq, not_true_eq_false] at hij ⊢
    all_goals first
      | exact hpm
      | exact hpm.symm
      | exact hz _ _
      | exact (hz _ _).symm
      | exact hd fun h => hij (congrArg _ (congrArg _ (Fin.succ_injective _ h)))
  · have hcores : (⋃ i, γ i '' (univ ×ˢ {0})) =
        Subtype.val ⁻¹' (⋃ i, β i '' (univ ×ˢ {0})) := by
      have hsplit : β 0 '' (univ ×ˢ {(0 : ℝ)}) =
          β 0 '' (Ici 0 ×ˢ {0}) ∪ β 0 '' (Iic 0 ×ˢ {0}) := by
        rw [← image_union, ← union_prod, union_comm, Iic_union_Ici]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_succ, γ, Fin.cons_zero, Fin.cons_succ, hpT, hmT, hrT,
        mem_preimage, hsplit, mem_union, or_assoc]
    let g := (IsEmbedding.subtypeVal (p := fun x : X => x ∈ ({β 0 (0, 0)}ᶜ : Set X))).comp
      (IsEmbedding.subtypeVal (p := fun x : ↥({β 0 (0, 0)}ᶜ : Set X) =>
        x ∈ (⋃ i, γ i '' (univ ×ˢ {0}))ᶜ))
    refine ⟨g.toHomeomorph.trans ((Homeomorph.setCongr ?_).trans e)⟩
    rw [range_comp, Subtype.range_coe_subtype, ofPred_mem_eq, hcores, ← preimage_compl,
      image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left, compl_subset_compl,
      singleton_subset_iff]
    exact mem_iUnion.2 ⟨0, (0, 0), ⟨trivial, rfl⟩, rfl⟩

/-- A space with at least one band keeps bands when suitably chosen points, as many as required,
are taken away. -/
theorem exists_finite_hasBands_compl (n : ℕ) : ∀ {X : Type u} [TopologicalSpace X] [T1Space X]
    {k : ℕ} (β : Fin (k + 1) → ℝ × ℝ → X), (∀ i, IsOpenEmbedding (β i)) →
    (Pairwise fun i j => Disjoint (range (β i)) (range (β j))) →
    (∀ i, IsClosed (β i '' (univ ×ˢ {0}))) →
    (∃ m, Nonempty (↥(⋃ i, β i '' (univ ×ˢ {0}))ᶜ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2))) →
    ∃ p : Fin n → X, Injective p ∧ HasBands ↥(range p)ᶜ := by
  induction n with
  | zero =>
    intro X _ _ k β hβ hd hc ⟨m, hm⟩
    refine ⟨Fin.elim0, fun i => i.elim0, HasBands.congr
      (?_ : X ≃ₜ _) ⟨_, β, hβ, hd, hc, m, hm⟩⟩
    exact (Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr (by simp))
  | succ n ih =>
    intro X _ _ k β hβ hd hc ⟨m, ⟨e⟩⟩
    obtain ⟨γ, hγ, hγd, hγc, he⟩ := exists_bands_compl_singleton hβ hd hc e
    obtain ⟨p, hp, hb⟩ := ih γ hγ hγd hγc ⟨m, he⟩
    refine ⟨Fin.cons (β 0 (0, 0)) (Subtype.val ∘ p), Fin.cons_injective_iff.2
      ⟨fun ⟨i, hi⟩ => (p i).2 hi, Subtype.val_injective.comp hp⟩, hb.congr ?_⟩
    refine ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph).trans
      (Homeomorph.setCongr ?_)
    ext x
    by_cases hx : x = β 0 (0, 0) <;>
      simp [Fin.range_cons, Subtype.exists, Subtype.ext_iff, eq_comm, hx]

/-- If a connected surface without some point has bands, at least one of them, then so has the
complement of each non-empty finite set in the surface. -/
theorem hasBands_compl_finite {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [PreconnectedSpace X] {v : X} {k : ℕ} (β : Fin (k + 1) → ℝ × ℝ → ↥({v}ᶜ : Set X))
    (hβ : ∀ i, IsOpenEmbedding (β i))
    (hd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hc : ∀ i, IsClosed (β i '' (univ ×ˢ {0})))
    (hm : ∃ m, Nonempty (↥(⋃ i, β i '' (univ ×ˢ {0}))ᶜ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2)))
    {P : Set X} (hP : P.Finite) (hne : P.Nonempty) : HasBands ↥Pᶜ := by
  obtain ⟨n, b, hb, hbP⟩ := hP.fin_param
  obtain _ | n := n
  · simp [← hbP, range_eq_empty] at hne
  obtain ⟨p, hp, hpB⟩ := exists_finite_hasBands_compl n β hβ hd hc hm
  obtain ⟨h, -, hh⟩ := SurfaceHomogeneous.exists_homeo_comp_eq
    (a := Fin.cons v (Subtype.val ∘ p)) (b := b)
    (Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => (p i).2 hi, Subtype.val_injective.comp hp⟩) hb
  let Q : Set X := (range (Fin.cons v (Subtype.val ∘ p) : Fin (n + 1) → X))ᶜ
  refine hpB.congr (((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph).trans
    ((Homeomorph.setCongr (?_ : _ = Q)).trans ((h.image Q).trans (Homeomorph.setCongr ?_))))
  · ext x
    by_cases hx : x = v <;>
      simp [Q, Fin.range_cons, Subtype.exists, Subtype.ext_iff, eq_comm, and_comm, hx]
  · rw [Homeomorph.image_compl, ← range_comp, ← hbP]
    exact congrArg (fun f => (range f)ᶜ) (funext hh)

end HomologyTheories
