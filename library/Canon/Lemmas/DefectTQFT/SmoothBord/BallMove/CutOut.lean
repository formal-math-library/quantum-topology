/-
Manifolds with collared ends without an open set that has a collared boundary.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Restrict
import Canon.Lemmas.OrientedStratified.BordOfInterior

/-!
# Cutting an open set out of a stratified bordism

If an open set with a two-sided collar of its boundary is removed from a stratified manifold with
collared ends, then its boundary is one more incoming end of the rest.

## Main result

* `OrientedStratified.IsCollared.cut`
-/

open Set Filter Topology SignedModel

noncomputable section

universe u

namespace OrientedStratified

section Embedding

variable {A P : Type*} [TopologicalSpace A] [TopologicalSpace P] {R : Set P}

theorem isOpenEmbedding_subtype_mk {g : A → P} (hg : IsOpenEmbedding g) (h : ∀ a, g a ∈ R) :
    IsOpenEmbedding fun a => (⟨g a, h a⟩ : R) :=
  ⟨hg.isEmbedding.codRestrict R h, by
    rw [show range (fun a => (⟨g a, h a⟩ : R)) = Subtype.val ⁻¹' range g from range_codRestrict h]
    exact hg.isOpen_range.preimage continuous_subtype_val⟩

/-- Half of an open cylinder that is cut by a set `R` is open in `R`. -/
theorem isOpenEmbedding_half {k : A × ℝ → P} (hk : IsOpenEmbedding k)
    (h : ∀ q, k q ∈ R ↔ 0 ≤ q.2) :
    IsOpenEmbedding fun p : A × (Ici 0 : Set ℝ) => (⟨k (p.1, p.2), (h _).2 p.2.2⟩ : R) :=
  let e : A × (Ici 0 : Set ℝ) ≃ₜ k ⁻¹' R :=
    { toFun := fun p => ⟨(p.1, p.2), (h _).2 p.2.2⟩
      invFun := fun q => (q.1.1, ⟨q.1.2, (h _).1 q.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  (hk.restrictPreimage R).comp e.isOpenEmbedding

end Embedding

namespace IsCollared

open Stratification

variable {n : ℕ} {M N S : Closed.{u} n} {X U U' : Type u} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace U'] {T : Stratification fullSpace (n + 1) U}
  {T' : Stratification fullSpace (n + 1) U'} {f : U → X} {g : U' → U}
  {c : M.carrier × (Ici 0 : Set ℝ) → X} {d : N.carrier × (Ici 0 : Set ℝ) → X}
  {k : S.carrier × ℝ → X} {R : Set X}

/-- **Cutting out**: let `k` be a collar of `S` on both sides, of which the closed set `R` contains
one. Then `R` has the ends of the whole manifold and the incoming end `S`. -/
theorem cut (h : IsCollared T f c d) (hg : IsOpenEmbedding g) (hT : ∀ x, T'.IsOrientedIsoAt T g x)
    (hk : IsOpenEmbedding k) (hkR : ∀ q, k q ∈ R ↔ 0 ≤ q.2)
    (hkT : ∀ p : S.carrier × (Ici 0 : Set ℝ), 0 < (p.2 : ℝ) →
      ∃ φ, S.strat.prodHalf.IsOrientedIsoAt T.toHalf φ p ∧ f ∘ φ =ᶠ[𝓝 p] fun q => k (q.1, q.2))
    (hfg : ∀ x, f x ∈ range (f ∘ g) ↔ f x ∈ R ∧ ∀ y, k (y, 0) ≠ f x)
    (hc : ∀ p, c p ∈ R \ range k) (hd : ∀ p, d p ∈ R \ range k) (hf : ∀ x, f (g x) ∈ R) :
    IsCollared (M := M.sum S) (N := N) T' (fun x => (⟨f (g x), hf x⟩ : R))
      (Sum.elim (fun p => ⟨c p, (hc p).1⟩) (fun p => ⟨k (p.1, p.2), (hkR _).2 p.2.2⟩) ∘
        Homeomorph.sumProdDistrib) (fun p => ⟨d p, (hd p).1⟩) := by
  have lift {Q : Type u} [TopologicalSpace Q] {S₀ : Stratification halfSpace (n + 1) Q} {e : Q → X}
      {p : Q} (he : ∃ φ, S₀.IsOrientedIsoAt T.toHalf φ p ∧ f ∘ φ =ᶠ[𝓝 p] e) (hp : e p ∈ R)
      (hpk : ∀ y, k (y, 0) ≠ e p) :
      ∃ φ, S₀.IsOrientedIsoAt T'.toHalf φ p ∧ f ∘ g ∘ φ =ᶠ[𝓝 p] e := by
    obtain ⟨φ, hφ, hφe⟩ := he
    have h1 : f (φ p) = e p := hφe.self_of_nhds
    obtain ⟨u, hu⟩ := (hfg (φ p)).2 (by rw [h1]; exact ⟨hp, hpk⟩)
    obtain ⟨ψ, hψ, hψφ⟩ := hφ.exists_lift (hT u).toHalf (h.isOpenEmbedding.injective hu)
    exact ⟨ψ, hψ, (hψφ.fun_comp f).trans hφe⟩
  have extend {P : Closed.{u} n} {j : P.carrier → M.carrier ⊕ S.carrier} (hj : IsOpenEmbedding j)
      (hjs : ∀ y, P.strat.IsOrientedIsoAt (M.sum S).strat j y)
      {e : (M.carrier ⊕ S.carrier) × (Ici 0 : Set ℝ) → R} {p : P.carrier × (Ici 0 : Set ℝ)}
      (h : ∃ φ, P.strat.prodHalf.IsOrientedIsoAt T'.toHalf φ p ∧
        f ∘ g ∘ φ =ᶠ[𝓝 p] fun q => e (j q.1, q.2)) :
      ∃ φ, (M.sum S).strat.prodHalf.IsOrientedIsoAt T'.toHalf φ (j p.1, p.2) ∧
        (fun x => (⟨f (g x), hf x⟩ : R)) ∘ φ =ᶠ[𝓝 (j p.1, p.2)] e := by
    obtain ⟨φ, hφ, hφe⟩ := h
    have h1 := hj.prodMap (.id (X := (Ici 0 : Set ℝ)))
    have h2 (q) : Function.extend (Prod.map j id) φ (fun _ => φ p) (Prod.map j id q) = φ q :=
      h1.injective.extend_apply _ _ _
    refine ⟨Function.extend (Prod.map j id) φ fun _ => φ p,
      ((hjs p.1).prodHalf p.2).of_comp_right (hφ.congr (.of_forall h2)), ?_⟩
    change ∀ᶠ q in 𝓝 (Prod.map j id p), _
    rw [← h1.map_nhds_eq p, eventually_map]
    exact hφe.mono fun q hq => Subtype.ext ((congrArg (fun u => f (g u)) (h2 q)).trans hq)
  refine
  { isOpenEmbedding := isOpenEmbedding_subtype_mk (h.isOpenEmbedding.comp hg) hf
    isOpenEmbedding_in := ?_
    isOpenEmbedding_out := isOpenEmbedding_subtype_mk h.isOpenEmbedding_out _
    disjoint_range := ?_
    compl_range := ?_
    exists_in := ?_
    exists_out := fun p hp => ?_ }
  · have h1 := isOpenEmbedding_subtype_mk h.isOpenEmbedding_in fun p => (hc p).1
    have h2 := isOpenEmbedding_half hk hkR
    exact (h1.sumElim h2 (h1.injective.sumElim h2.injective fun p q hpq =>
      (hc p).2 ⟨(q.1, q.2), (congrArg Subtype.val hpq).symm⟩)).comp
        Homeomorph.sumProdDistrib.isOpenEmbedding
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨p | p, t⟩, rfl⟩ ⟨r, hr⟩
    · exact disjoint_left.1 h.disjoint_range ⟨(p, t), rfl⟩ ⟨r, congrArg Subtype.val hr⟩
    · exact (hd r).2 ⟨(p, t), (congrArg Subtype.val hr).symm⟩
  · ext ⟨x, hx⟩
    constructor
    · intro hxf
      by_cases hxf' : x ∈ range f
      · obtain ⟨u, rfl⟩ := hxf'
        have h1 : ¬∀ y, k (y, 0) ≠ f u := fun h1 => by
          obtain ⟨v, hv⟩ := (hfg u).2 ⟨hx, h1⟩
          exact hxf ⟨v, Subtype.ext hv⟩
        push Not at h1
        obtain ⟨y, hy⟩ := h1
        exact .inl ⟨.inr y, Subtype.ext hy⟩
      · rcases h.compl_range.le hxf' with ⟨y, hy⟩ | ⟨y, hy⟩
        exacts [.inl ⟨.inl y, Subtype.ext hy⟩, .inr ⟨y, Subtype.ext hy⟩]
    · rintro (⟨y | y, hy⟩ | ⟨y, hy⟩) ⟨v, hv⟩
      · exact h.compl_range.ge (Or.inl ⟨y, congrArg Subtype.val hy⟩)
          ⟨g v, congrArg Subtype.val hv⟩
      · exact ((hfg (g v)).1 ⟨v, rfl⟩).2 y (congrArg Subtype.val (hy.trans hv.symm))
      · exact h.compl_range.ge (Or.inr ⟨y, congrArg Subtype.val hy⟩)
          ⟨g v, congrArg Subtype.val hv⟩
  · rintro ⟨y | y, t⟩ (ht : 0 < (t : ℝ))
    · exact extend .inl isOrientedIsoAt_inl (p := (y, t)) (lift (h.exists_in (y, t) ht) (hc _).1
        fun z hz => (hc _).2 ⟨_, hz⟩)
    · exact extend .inr isOrientedIsoAt_inr (p := (y, t)) (lift (hkT (y, t) ht) ((hkR _).2 t.2)
        fun z hz => ht.ne (congrArg Prod.snd (hk.injective hz)))
  · obtain ⟨φ, hφ, hφd⟩ := lift (h.exists_out p hp) (hd _).1 fun z hz => (hd _).2 ⟨_, hz⟩
    exact ⟨φ, hφ, hφd.mono fun _ h => Subtype.ext h⟩

end IsCollared

end OrientedStratified

end
