/-
Squares of band families: thin neighbourhoods, vertical sides, dual loops.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Lower.Crossings
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Basic
import Canon.Lemmas.SkeinStructure.Guts.CrossCount
import Canon.Lemmas.TopManifold.Double
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The squares of a band family

A square of a band family is the middle of a product neighbourhood in any open set that holds it.
It meets the parabolic part in its two vertical sides, so whether the ends of a vertical side are
joined in the parabolic part inside `P` depends on the range alone.  When the squares do not
separate the space together, each is crossed once by a loop that misses the others.

## Main results

* `SkeinStructure.Guts.IsBandFamily.exists_collars`
* `SkeinStructure.Guts.IsBandFamily.isPreconnected_compl_biUnion`
* `SkeinStructure.Guts.IsBandFamily.mem_parabolic_iff`
* `SkeinStructure.Guts.IsBandFamily.not_joinedIn_of_range_eq`
* `SkeinStructure.Guts.exists_dual_loop`
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- A product neighbourhood reparametrised to lie in an open set round its middle. -/
theorem exists_shrink {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {c : Z × ℝ → X}
    (hc : IsOpenEmbedding c) {U : Set X} (hU : IsOpen U) (hcU : ∀ z, c (z, 0) ∈ U) :
    ∃ c' : Z × ℝ → X, IsOpenEmbedding c' ∧ (∀ z, c' (z, 0) = c (z, 0)) ∧ range c' ⊆ U := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hU.preimage hc.continuous) (show (univ : Set Z) ×ˢ {(0 : ℝ)} ⊆ c ⁻¹' U by
      rintro ⟨z, t⟩ ⟨-, rfl⟩
      exact hcU z)
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (h0 rfl))
  let e := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  have he : IsOpenEmbedding e :=
    e.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  refine ⟨c ∘ Prod.map id e, hc.comp (IsOpenEmbedding.id.prodMap he), fun z => by
    simp [e, OpenPartialHomeomorph.univBall_apply_zero], ?_⟩
  rintro _ ⟨⟨z, t⟩, rfl⟩
  exact huv ⟨hu (mem_univ z), hεv (OpenPartialHomeomorph.univBall_target (0 : ℝ) hε ▸
    e.map_source (OpenPartialHomeomorph.univBall_source (0 : ℝ) ε ▸ mem_univ t))⟩

namespace IsBandFamily

variable {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}

/-- A square is the middle of a product neighbourhood inside any open set that holds it. -/
theorem exists_collar [T2Space X] (H : IsBandFamily P a q) (j : Fin l) {U : Set X}
    (hU : IsOpen U) (hjU : range (q j) ⊆ U) :
    ∃ c : (I × I) × ℝ → X, IsOpenEmbedding c ∧ (∀ p, c (p, 0) = q j p) ∧ range c ⊆ U ∧
      core c = range (q j) := by
  obtain ⟨c₀, hc₀, hr, -, -⟩ := (H.square j).2.1
  let φ : I × I ≃ₜ I × I := (H.square j).1.toHomeomorph.trans ((Homeomorph.setCongr hr.symm).trans
    (hc₀.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.symm)
  have hφ : ∀ p, c₀ (φ p, 0) = q j p := fun p =>
    congrArg Subtype.val ((hc₀.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
      |>.apply_symm_apply ⟨q j p, hr.symm ▸ mem_range_self p⟩)
  obtain ⟨c, hc, hc0, hcU⟩ :=
    exists_shrink (hc₀.comp (φ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
    hU fun p => hjU ⟨p, (hφ p).symm⟩
  refine ⟨c, hc, fun p => (hc0 p).trans (hφ p), hcU, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, (rfl : t = 0), rfl⟩
    exact ⟨p, ((hc0 p).trans (hφ p)).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(p, 0), rfl, (hc0 p).trans (hφ p)⟩

/-- The squares have product neighbourhoods in a given open set, each missing the other squares. -/
theorem exists_collars [T2Space X] (H : IsBandFamily P a q) {U : Set X} (hU : IsOpen U)
    (hqU : ∀ j, range (q j) ⊆ U) :
    ∃ c : Fin l → (I × I) × ℝ → X, (∀ j, IsOpenEmbedding (c j)) ∧ (∀ j, core (c j) = range (q j)) ∧
      (∀ j p, c j (p, 0) = q j p) ∧ (∀ j, range (c j) ⊆ U) ∧
      Pairwise fun i j => Disjoint (range (c i)) (core (c j)) := by
  choose c hc hc0 hsub hcore using fun j => H.exists_collar j
    (U := U ∩ (⋃ i ∈ ({j}ᶜ : Set (Fin l)), range (q i))ᶜ)
    (hU.inter ((toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_range (q i).continuous).isClosed).isOpen_compl) fun x hx => ⟨hqU j hx, fun h => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (H.disjoint (i := Sum.inr j) (j := Sum.inr i)
          (by simpa [eq_comm] using hi)) hx hxi⟩
  exact ⟨c, hc, hcore, hc0, fun j => (hsub j).trans inter_subset_left,
    fun i j hij => disjoint_left.2 fun x hx h =>
      (hsub i hx).2 (mem_iUnion₂.2 ⟨j, Ne.symm hij, hcore j ▸ h⟩)⟩

/-- Some of the squares do not separate when all of them together do not. -/
theorem isPreconnected_compl_biUnion [T2Space X] (H : IsBandFamily P a q)
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ) (S : Set (Fin l)) :
    IsPreconnected (⋃ j ∈ S, range (q j))ᶜ := by
  refine hsep.subset_closure
    (compl_subset_compl.2 (iUnion₂_subset fun j _ => subset_iUnion (fun i => range (q i)) j))
    fun x _ => ?_
  by_cases hx : x ∈ ⋃ i, range (q i)
  swap
  · exact subset_closure hx
  obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨c, hc, hcore, hc0, -, hd⟩ := H.exists_collars isOpen_univ fun _ => subset_univ _
  rw [← hc0 i p]
  refine map_mem_closure (f := fun t : ℝ => c i (p, t)) (s := {0}ᶜ)
    ((hc i).continuous.comp (by fun_prop))
    ((dense_compl_singleton (0 : ℝ)) 0) fun t ht h => ?_
  obtain ⟨i', hi'⟩ := mem_iUnion.1 h
  rw [← hcore] at hi'
  by_cases hii : i = i'
  · subst hii
    obtain ⟨r, hr, e⟩ := hi'
    exact ht ((congrArg Prod.snd ((hc i).injective e)).symm.trans hr)
  · exact disjoint_left.1 (hd hii) (mem_range_self _) hi'

/-- One square does not separate when all of them together do not. -/
theorem isPreconnected_compl_range [T2Space X] (H : IsBandFamily P a q)
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ) (j : Fin l) : IsPreconnected (range (q j))ᶜ := by
  simpa using H.isPreconnected_compl_biUnion hsep {j}

/-- A square meets the parabolic part in its two vertical sides. -/
theorem mem_parabolic_iff [T2Space X] (hX : IsPared P) (H : IsBandFamily P a q) (j : Fin l)
    (p : I × I) : q j p ∈ parabolic P ↔ p.1 = 0 ∨ p.1 = 1 := by
  obtain ⟨c, hc, hc0, -, -⟩ := H.exists_collar j isOpen_univ (subset_univ _)
  have hbd : ∀ p, q j p ∈ TopManifold.boundary 3 X ↔
      (p.1 = 0 ∨ p.1 = 1) ∨ (p.2 = 0 ∨ p.2 = 1) := fun p => hc0 p ▸
    (show IsSquareCollar (c '' {r | r.1.2 = 0 ∨ r.1.2 = 1}) c from
      ⟨hc, fun _ => hc.injective.mem_set_image⟩).mem_boundary_iff (p, 0)
  have hcl : IsClosed (TopManifold.boundary 3 X) :=
    TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
      hX.isManifold.exists_halfSpace_chart x
  constructor
  · intro h
    rcases (hbd p).1 (closure_minimal sdiff_subset hcl h) with h1 | h1
    · exact h1
    · exact H.corner j p (((H.square j).2.2 p).2 h1) h
  · intro h1
    have hd : Dense ({0, 1}ᶜ : Set I) := by
      have := (dense_univ (X := I)).sdiff_finite (toFinite ({0, 1} : Set I))
      rwa [← compl_eq_univ_sdiff] at this
    refine map_mem_closure (f := fun v => q j (p.1, v))
      (t := TopManifold.boundary 3 X \ P) (by fun_prop) (hd p.2) fun v hv => ?_
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff] at hv
    exact ⟨(hbd (p.1, v)).2 (Or.inl h1), fun h => hv (((H.square j).2.2 (p.1, v)).1 h)⟩

/-- Whether the two ends of a vertical side are joined in the parabolic part inside `P` depends
only on the range of the square. -/
theorem not_joinedIn_of_range_eq [T2Space X] (hX : IsPared P) (H : IsBandFamily P a q)
    {k' l' : ℕ} {a' : Fin k' → C(Circle × I, X)} {q' : Fin l' → C(I × I, X)}
    (H' : IsBandFamily P a' q') {i : Fin l'} {j : Fin l} (hij : range (q' i) = range (q j))
    (hA : ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1)))
    (e : I) (he : e = 0 ∨ e = 1) :
    ¬ JoinedIn (P ∩ parabolic P) (q' i (e, 0)) (q' i (e, 1)) := by
  let side : I → Set X := fun e => range fun v => q j (e, v)
  have hcl : ∀ e, IsClosed (side e) := fun e => (isCompact_range (by fun_prop)).isClosed
  have hsub : (range fun v => q' i (e, v)) ⊆ side 0 ∪ side 1 := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨⟨e₁, w⟩, hw⟩ := hij.subset (mem_range_self (e, v))
    show q' i (e, v) ∈ _
    rcases (H.mem_parabolic_iff hX j (e₁, w)).1
        (hw ▸ (H'.mem_parabolic_iff hX i (e, v)).2 he) with h | h
    · exact Or.inl ⟨w, show q j (0, w) = _ by rw [← hw, show e₁ = 0 from h]⟩
    · exact Or.inr ⟨w, show q j (1, w) = _ by rw [← hw, show e₁ = 1 from h]⟩
  have hdisj : side 0 ∩ side 1 = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨v, rfl⟩, w, hw⟩
    exact absurd (congrArg Prod.fst ((H.square j).1.injective hw)) one_ne_zero
  obtain ⟨e₁, he₁, hside⟩ : ∃ e₁ : I, (e₁ = 0 ∨ e₁ = 1) ∧
      (range fun v => q' i (e, v)) ⊆ side e₁ := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_range (f := fun v => q' i (e, v)) (by fun_prop)) _ _ (hcl 0) (hcl 1) hsub
        (by rw [hdisj, inter_empty]) with h | h
    exacts [⟨0, Or.inl rfl, h⟩, ⟨1, Or.inr rfl, h⟩]
  obtain ⟨v, hv : q j (e₁, v) = q' i (e, 0)⟩ := hside (mem_range_self 0)
  obtain ⟨w, hw : q j (e₁, w) = q' i (e, 1)⟩ := hside (mem_range_self 1)
  have hvP : v = 0 ∨ v = 1 :=
    ((H.square j).2.2 (e₁, v)).1 (hv ▸ ((H'.square i).2.2 (e, 0)).2 (Or.inl rfl))
  have hwP : w = 0 ∨ w = 1 :=
    ((H.square j).2.2 (e₁, w)).1 (hw ▸ ((H'.square i).2.2 (e, 1)).2 (Or.inr rfl))
  have hvw : v ≠ w := fun h => by
    have := (H'.square i).1.injective (hv.symm.trans ((congrArg (fun u => q j (e₁, u)) h).trans hw))
    exact zero_ne_one (congrArg Prod.snd this)
  rw [← hv, ← hw]
  rcases hvP with rfl | rfl <;> rcases hwP with rfl | rfl
  exacts [absurd rfl hvw, hA e₁ he₁, fun h => hA e₁ he₁ h.symm, absurd rfl hvw]

/-- A homeomorphism keeping `P` carries squares whose ends are not joined to such squares. -/
theorem _root_.SkeinStructure.Guts.not_joinedIn_image (e : X ≃ₜ X) (he : e '' P = P) {x y : X}
    (h : ¬ JoinedIn (P ∩ parabolic P) x y) :
    ¬ JoinedIn (P ∩ parabolic P) (e x) (e y) := fun h' => h <| by
  have hsymm : e.symm '' P = P := by
    conv_lhs => rw [← he]
    exact e.toEquiv.symm_image_image P
  refine ⟨(h'.somePath.map e.symm.continuous).cast (e.symm_apply_apply x).symm
    (e.symm_apply_apply y).symm, fun t => ?_⟩
  obtain ⟨h1, h2⟩ := h'.somePath_mem t
  exact ⟨hsymm.subset (mem_image_of_mem _ h1),
    (image_parabolic_homeomorph e.symm hsymm).subset (mem_image_of_mem _ h2)⟩

end IsBandFamily

/-- Each of finitely many two-sided middles that do not separate together is crossed once by a
loop that misses the others. -/
theorem exists_dual_loop [T2Space X] [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    {ι : Type*} [Finite ι] [DecidableEq ι] {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (z₀ : Z) {c : ι → Z × ℝ → X} (hc : ∀ i, IsOpenEmbedding (c i))
    (hcl : ∀ i, IsClosed (core (c i)))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (core (c j)))
    (hsep : IsPreconnected (⋃ i, core (c i))ᶜ) (x₀ : X) (i : ι) :
    ∃ γ : Path x₀ x₀, ∀ j, crossCount (hc j) (hcl j) γ = if j = i then 1 else 0 := by
  have hoff : ∀ t : ℝ, t ≠ 0 → c i (z₀, t) ∈ (⋃ j, core (c j))ᶜ := fun t ht h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hij : i = j
    · subst hij
      obtain ⟨p, hp, e⟩ := hj
      exact ht ((congrArg Prod.snd ((hc i).injective e)).symm.trans hp)
    · exact disjoint_left.1 (hdis hij) (mem_range_self _) hj
  obtain ⟨ρ, hρ⟩ : JoinedIn (⋃ j, core (c j))ᶜ (c i (z₀, 1)) (c i (z₀, -1)) := by
    have hU : IsOpen (⋃ j, core (c j))ᶜ := (isClosed_iUnion_of_finite hcl).isOpen_compl
    exact (hU.isConnected_iff_isPathConnected.1 ⟨⟨_, hoff 1 one_ne_zero⟩, hsep⟩).joinedIn _
      (hoff 1 one_ne_zero) _ (hoff _ (by norm_num))
  let cross : Path (c i (z₀, -1)) (c i (z₀, 1)) :=
    { toFun := fun t => c i (z₀, 2 * (t : ℝ) - 1)
      continuous_toFun := (hc i).continuous.comp (by fun_prop)
      source' := by norm_num
      target' := by norm_num }
  let η := PathConnectedSpace.somePath x₀ (c i (z₀, -1))
  refine ⟨(η.trans (cross.trans ρ)).trans η.symm, fun j => ?_⟩
  have hρ0 : crossCount (hc j) (hcl j) ρ = 0 :=
    crossCount_of_forall_notMem _ fun t h => hρ t (mem_iUnion.2 ⟨j, h⟩)
  rw [crossCount_trans, crossCount_trans, crossCount_trans, crossCount_symm, hρ0]
  suffices crossCount (hc j) (hcl j) cross = if j = i then 1 else 0 by omega
  by_cases hij : j = i
  · subst hij
    rw [if_pos rfl, crossCount_of_forall_mem_range _ fun t => mem_range_self _,
      upperCount_apply (hc j),
      upperCount_apply (hc j)]
    norm_num
  · rw [if_neg hij]
    exact crossCount_of_forall_notMem _ fun t h =>
      disjoint_left.1 (hdis (Ne.symm hij)) (mem_range_self _) h

end SkeinStructure.Guts

end
