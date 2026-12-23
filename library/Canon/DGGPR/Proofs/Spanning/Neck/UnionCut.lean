/-
Sphere cuts of a part of a disjoint union of decorated cobordisms.
-/
import Canon.Lemmas.DGGPR.LawsHold.UnionCongr
import Canon.DGGPR.Proofs.Spanning.Neck.Exterior
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# Sphere cuts in disjoint unions

An exterior variation of the first part of a disjoint union extends over the union by the
identity on the second part, so a cut of the first part is a cut of the union.

## Main results

* `DGGPR.DecoratedCobordism.IsSphereCut.union_left`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Manifold

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A class of a disjoint union is determined by its restrictions to the two parts. -/
theorem eq_of_map_sum_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a b : singularCohomologyB ℝ (X ⊕ Y) ℝ 1}
    (hl : singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(X, X ⊕ Y)) a =
      singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(X, X ⊕ Y)) b)
    (hr : singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) a =
      singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b) : a = b :=
  sub_eq_zero.1 (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 _
    (by rw [map_sub, hl, sub_self]) (by rw [map_sub, hr, sub_self]))

/-- The pairs of classes of the two ends that extend over a disjoint union are those whose
restrictions extend over the two parts. -/
theorem exists_extension_union_iff {R S R' S' : ClosedOrientedManifold 2} {W : BordismB R S}
    {W' : BordismB R' S'} {V : BordismB (R.sum R') (S.sum S')}
    {χ : (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier}
    (hχ : CGP.IsBordismEquiv (W.sum W') V χ)
    (a : singularCohomologyB ℝ (R.sum R').carrier ℝ 1)
    (d : singularCohomologyB ℝ (S.sum S').carrier ℝ 1) :
    (∃ c, singularCohomologyB.map ℝ ℝ 1 V.inEnd c = a ∧
        singularCohomologyB.map ℝ ℝ 1 V.outEnd c = d) ↔
      (∃ c, singularCohomologyB.map ℝ ℝ 1 W.inEnd c =
            singularCohomologyB.map ℝ ℝ 1
              (ContinuousMap.sumInl : C(R.carrier, (R.sum R').carrier)) a ∧
          singularCohomologyB.map ℝ ℝ 1 W.outEnd c =
            singularCohomologyB.map ℝ ℝ 1
              (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)) d) ∧
        ∃ c, singularCohomologyB.map ℝ ℝ 1 W'.inEnd c =
            singularCohomologyB.map ℝ ℝ 1
              (ContinuousMap.sumInr : C(R'.carrier, (R.sum R').carrier)) a ∧
          singularCohomologyB.map ℝ ℝ 1 W'.outEnd c =
            singularCohomologyB.map ℝ ℝ 1
              (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) d := by
  let f : C((W.sum W').carrier, V.carrier) := ⟨χ, χ.continuous⟩
  let g : C(V.carrier, (W.sum W').carrier) := ⟨χ.symm, χ.symm.continuous⟩
  let l : C(W.carrier, (W.sum W').carrier) := ContinuousMap.sumInl
  let r : C(W'.carrier, (W.sum W').carrier) := ContinuousMap.sumInr
  have h1 : (f.comp l).comp W.inEnd = V.inEnd.comp
      (ContinuousMap.sumInl : C(R.carrier, (R.sum R').carrier)) :=
    ContinuousMap.ext fun x => hχ.apply_inEnd (Sum.inl x)
  have h2 : (f.comp l).comp W.outEnd = V.outEnd.comp
      (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier)) :=
    ContinuousMap.ext fun x => hχ.apply_outEnd (Sum.inl x)
  have h3 : (f.comp r).comp W'.inEnd = V.inEnd.comp
      (ContinuousMap.sumInr : C(R'.carrier, (R.sum R').carrier)) :=
    ContinuousMap.ext fun x => hχ.apply_inEnd (Sum.inr x)
  have h4 : (f.comp r).comp W'.outEnd = V.outEnd.comp
      (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier)) :=
    ContinuousMap.ext fun x => hχ.apply_outEnd (Sum.inr x)
  have h5 : ∀ c, singularCohomologyB.map ℝ ℝ 1 W.inEnd (singularCohomologyB.map ℝ ℝ 1 (f.comp l) c)
      = singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(R.carrier, (R.sum R').carrier))
        (singularCohomologyB.map ℝ ℝ 1 V.inEnd c) := fun c =>
    ((map_map_singularCohomology _ _ c).trans
      (congrArg (fun h => singularCohomologyB.map ℝ ℝ 1 h c) h1)).trans
      (map_map_singularCohomology _ _ c).symm
  have h6 : ∀ c, singularCohomologyB.map ℝ ℝ 1 W.outEnd (singularCohomologyB.map ℝ ℝ 1 (f.comp l) c)
      = singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(S.carrier, (S.sum S').carrier))
        (singularCohomologyB.map ℝ ℝ 1 V.outEnd c) := fun c =>
    ((map_map_singularCohomology _ _ c).trans
      (congrArg (fun h => singularCohomologyB.map ℝ ℝ 1 h c) h2)).trans
      (map_map_singularCohomology _ _ c).symm
  have h7 : ∀ c, singularCohomologyB.map ℝ ℝ 1 W'.inEnd (singularCohomologyB.map ℝ ℝ 1 (f.comp r) c)
      = singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(R'.carrier, (R.sum R').carrier))
        (singularCohomologyB.map ℝ ℝ 1 V.inEnd c) := fun c =>
    ((map_map_singularCohomology _ _ c).trans
      (congrArg (fun h => singularCohomologyB.map ℝ ℝ 1 h c) h3)).trans
      (map_map_singularCohomology _ _ c).symm
  have h8 : ∀ c,
      singularCohomologyB.map ℝ ℝ 1 W'.outEnd (singularCohomologyB.map ℝ ℝ 1 (f.comp r) c)
      = singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(S'.carrier, (S.sum S').carrier))
        (singularCohomologyB.map ℝ ℝ 1 V.outEnd c) := fun c =>
    ((map_map_singularCohomology _ _ c).trans
      (congrArg (fun h => singularCohomologyB.map ℝ ℝ 1 h c) h4)).trans
      (map_map_singularCohomology _ _ c).symm
  constructor
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨⟨_, h5 c, h6 c⟩, _, h7 c, h8 c⟩
  · rintro ⟨⟨c₁, a₁, d₁⟩, c₂, a₂, d₂⟩
    obtain ⟨c, hl, hr⟩ :=
      singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 c₁ c₂
    have hfg : g.comp f = ContinuousMap.id _ := ContinuousMap.ext χ.symm_apply_apply
    have hcl : singularCohomologyB.map ℝ ℝ 1 (f.comp l) (singularCohomologyB.map ℝ ℝ 1 g c) = c₁ :=
      ((map_map_singularCohomology _ _ c).trans
        (congrArg (fun h => singularCohomologyB.map ℝ ℝ 1 h c)
          ((ContinuousMap.comp_assoc g f l).symm.trans (by rw [hfg, ContinuousMap.id_comp])))).trans
        hl
    have hcr : singularCohomologyB.map ℝ ℝ 1 (f.comp r) (singularCohomologyB.map ℝ ℝ 1 g c) = c₂ :=
      ((map_map_singularCohomology _ _ c).trans
        (congrArg (fun h => singularCohomologyB.map ℝ ℝ 1 h c)
          ((ContinuousMap.comp_assoc g f r).symm.trans (by rw [hfg, ContinuousMap.id_comp])))).trans
        hr
    exact ⟨singularCohomologyB.map ℝ ℝ 1 g c,
      eq_of_map_sum_eq (((h5 _).symm.trans (congrArg _ hcl)).trans a₁)
        (((h7 _).symm.trans (congrArg _ hcr)).trans a₂),
      eq_of_map_sum_eq (((h6 _).symm.trans (congrArg _ hcl)).trans d₁)
        (((h8 _).symm.trans (congrArg _ hcr)).trans d₂)⟩

namespace IsSphereCut

variable {S T S₂ T₂ : DecoratedSurface C}

/-- **A cut of the first part of a disjoint union is a cut of the union.**  The inclusion of the
first part depends on the union alone. -/
theorem union_left {M : DecoratedCobordism S T} {N : DecoratedCobordism S₂ T₂}
    {U : DecoratedCobordism (S.sum S₂) (T.sum T₂)} (u : M.IsDisjointUnion N U) :
    ∃ a : M.toBordismB.carrier → U.toBordismB.carrier,
      ∀ {M' : DecoratedCobordism S T} {e : M'.toBordismB.carrier → M.toBordismB.carrier}
        {φ₁ φ₂ : ℝ × ℝ × ℝ → M'.toBordismB.carrier} {F₁ F₂ : Figure C},
        IsSphereCut M M' e φ₁ φ₂ F₁ F₂ →
        ∀ {U' : DecoratedCobordism (S.sum S₂) (T.sum T₂)}, M'.IsDisjointUnion N U' →
        ∃ (a' : M'.toBordismB.carrier → U'.toBordismB.carrier)
          (E : U'.toBordismB.carrier → U.toBordismB.carrier),
          IsSphereCut U U' E (a' ∘ φ₁) (a' ∘ φ₂) F₁ F₂ ∧ ∀ p, E (a' p) = a (e p) := by
  obtain ⟨χ, hχ, hf₁, hf₂, hw⟩ := u
  refine ⟨χ ∘ Sum.inl, fun {M' e φ₁ φ₂ F₁ F₂} h {U'} u' => ?_⟩
  obtain ⟨χ', hχ', hf₁', hf₂', hw'⟩ := u'
  let a : M.toBordismB.carrier → U.toBordismB.carrier := χ ∘ Sum.inl
  let b : N.toBordismB.carrier → U.toBordismB.carrier := χ ∘ Sum.inr
  let a' : M'.toBordismB.carrier → U'.toBordismB.carrier := χ' ∘ Sum.inl
  let b' : N.toBordismB.carrier → U'.toBordismB.carrier := χ' ∘ Sum.inr
  let E : U'.toBordismB.carrier → U.toBordismB.carrier := χ ∘ Sum.map e id ∘ χ'.symm
  have hEa : ∀ p, E (a' p) = a (e p) := fun p =>
    congrArg (χ ∘ Sum.map e id) (χ'.symm_apply_apply (Sum.inl p))
  have hEb : ∀ q, E (b' q) = b q := fun q =>
    congrArg (χ ∘ Sum.map e id) (χ'.symm_apply_apply (Sum.inr q))
  have hcases : ∀ x, (∃ p, a' p = x) ∨ ∃ q, b' q = x := fun x => by
    rcases hx : χ'.symm x with p | q
    · exact Or.inl ⟨p, (congrArg χ' hx).symm.trans (χ'.apply_symm_apply x)⟩
    · exact Or.inr ⟨q, (congrArg χ' hx).symm.trans (χ'.apply_symm_apply x)⟩
  have ha : Function.Injective a := χ.injective.comp Sum.inl_injective
  have ha' : Function.Injective a' := χ'.injective.comp Sum.inl_injective
  have hb : Function.Injective b := χ.injective.comp Sum.inr_injective
  set K := φ₁ '' spaceBall 1 ∪ φ₂ '' spaceBall 1
  have hbK : ∀ q, b' q ∉ a' '' K := fun q ⟨p, _, hp⟩ => Sum.inl_ne_inr (χ'.injective hp)
  have hlo : ∀ {p}, p ∉ K → a' p ∉ a' '' K := fun hp hp' => hp (ha'.mem_set_image.1 hp')
  have hLDa : ∀ p, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a p :=
    fun p => (isLocalDiffeomorphAt_inl p).comp _ _ (χ.isLocalDiffeomorph _)
  have hLDa' : ∀ p, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ a' p :=
    fun p => (isLocalDiffeomorphAt_inl p).comp _ _ (χ'.isLocalDiffeomorph _)
  have hLDb : ∀ p, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ b p :=
    fun p => (isLocalDiffeomorphAt_inr p).comp _ _ (χ.isLocalDiffeomorph _)
  have hLDb' : ∀ p, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ b' p :=
    fun p => (isLocalDiffeomorphAt_inr p).comp _ _ (χ'.isLocalDiffeomorph _)
  have hPa' : ∀ p, M'.toBordismB.orientation.PreservesAt U'.toBordismB.orientation a' p :=
    fun p => (hχ'.1 _).comp
      (Manifold.Orientation.preserves_inl M'.toBordismB.orientation N.toBordismB.orientation p)
      (χ'.mdifferentiable (by simp) _) ((isLocalDiffeomorphAt_inl p).mdifferentiableAt
        (n := ∞) (by simp))
  have hPb' : ∀ p, N.toBordismB.orientation.PreservesAt U'.toBordismB.orientation b' p :=
    fun p => (hχ'.1 _).comp
      (Manifold.Orientation.preserves_inr M'.toBordismB.orientation N.toBordismB.orientation p)
      (χ'.mdifferentiable (by simp) _) ((isLocalDiffeomorphAt_inr p).mdifferentiableAt
        (n := ∞) (by simp))
  have hPa : ∀ p, M.toBordismB.orientation.PreservesAt U.toBordismB.orientation a p :=
    fun p => (hχ.1 _).comp
      (Manifold.Orientation.preserves_inl M.toBordismB.orientation N.toBordismB.orientation p)
      (χ.mdifferentiable (by simp) _) ((isLocalDiffeomorphAt_inl p).mdifferentiableAt
        (n := ∞) (by simp))
  have hPb : ∀ p, N.toBordismB.orientation.PreservesAt U.toBordismB.orientation b p :=
    fun p => (hχ.1 _).comp
      (Manifold.Orientation.preserves_inr M.toBordismB.orientation N.toBordismB.orientation p)
      (χ.mdifferentiable (by simp) _) ((isLocalDiffeomorphAt_inr p).mdifferentiableAt
        (n := ∞) (by simp))
  have hall : ∀ x ∉ a' '' K, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E x ∧
      U'.toBordismB.orientation.PreservesAt U.toBordismB.orientation E x := by
    intro x hx
    rcases hcases x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have hp : p ∉ K := fun hp => hx ⟨p, hp, rfl⟩
      have hd := (h.exterior.isLocalDiffeomorphAt p hp).comp (𝓡∂ (2 + 1)) _ (hLDa (e p))
      have ho := (hPa (e p)).comp (h.exterior.preservesAt p hp)
        ((hLDa (e p)).mdifferentiableAt (by simp))
        ((h.exterior.isLocalDiffeomorphAt p hp).mdifferentiableAt (by simp))
      rw [show a ∘ e = E ∘ a' from funext fun w => (hEa w).symm] at hd ho
      have hE := isLocalDiffeomorphAt_of_comp_right (hLDa' p) hd
      exact ⟨hE, Manifold.Orientation.PreservesAt.of_comp_right (hPa' p) ho
        (hE.mdifferentiableAt (by simp)) ((hLDa' p).mdifferentiableAt (by simp))⟩
    · have hd := hLDb q
      have ho := hPb q
      rw [show b = E ∘ b' from funext fun w => (hEb w).symm] at hd ho
      have hE := isLocalDiffeomorphAt_of_comp_right (hLDb' q) hd
      exact ⟨hE, Manifold.Orientation.PreservesAt.of_comp_right (hPb' q) ho
        (hE.mdifferentiableAt (by simp)) ((hLDb' q).mdifferentiableAt (by simp))⟩
  have key : ∀ {u u' v v'}, u = u' → v = v' → u ∉ a' '' K → E u = v →
      u' ∉ a' '' K ∧ E u' = v' := fun h₁ h₂ h₃ h₄ => by
    subst h₁ h₂
    exact ⟨h₃, h₄⟩
  have hA : ((M'.graph.figure.map a').part (a' '' K)ᶜ).map E = M.graph.figure.map a := by
    rw [BordismFigure.part_map, show a' ⁻¹' (a' '' K)ᶜ = Kᶜ from
      Set.ext fun p => ⟨fun hp hK => hp ⟨p, hK, rfl⟩, hlo⟩,
      BordismFigure.map_map_of_mem a' E (M'.graph.figure.part Kᶜ)
        (fun z _ => (hLDa' z.1).mdifferentiableAt (by simp))
        (fun z hz => (hall _ (hlo hz.2)).1.mdifferentiableAt (by simp)),
      show E ∘ a' = a ∘ e from funext hEa, ← h.exterior.figure,
      BordismFigure.map_map_of_mem e a (M'.graph.figure.part Kᶜ)
        (fun z hz => (h.exterior.isLocalDiffeomorphAt z.1 hz.2).mdifferentiableAt (by simp))
        (fun z _ => (hLDa _).mdifferentiableAt (by simp))]
  have hB : ((N.graph.figure.map b').part (a' '' K)ᶜ).map E = N.graph.figure.map b := by
    rw [BordismFigure.part_map, show b' ⁻¹' (a' '' K)ᶜ = univ from eq_univ_of_forall hbK,
      BordismFigure.part_univ,
      BordismFigure.map_map_of_mem b' E N.graph.figure
        (fun z _ => (hLDb' z.1).mdifferentiableAt (by simp))
        (fun z _ => (hall _ (hbK z.1)).1.mdifferentiableAt (by simp)),
      show E ∘ b' = b from funext hEb]
  refine ⟨a', E, h.transport ?_ ha ha' hEa (fun p _ => ⟨hLDa' p, hPa' p⟩) (fun B _ => ?_)
    (fun w hw => ?_) (fun x hx y hy hxy => ?_), hEa⟩
  · exact
    { isClosed := (h.exterior.isClosed.isCompact.image
        (χ'.continuous.comp continuous_inl)).isClosed
      weight := by rw [hw, hw', h.exterior.weight]
      extends_iff := fun c d => (exists_extension_union_iff hχ' c d).trans
        ((and_congr_left' (h.exterior.extends_iff _ _)).trans
          (exists_extension_union_iff hχ c d).symm)
      exists_inCollar := by
        obtain ⟨ε, hε, hc⟩ := h.exterior.exists_inCollar
        obtain ⟨-, ⟨ε₁, hε₁, hc₁⟩, -⟩ := hχ
        obtain ⟨-, ⟨ε₂, hε₂, hc₂⟩, -⟩ := hχ'
        refine ⟨min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), ?_⟩
        rintro ⟨t, x | x⟩ hp <;>
          obtain ⟨hp₀, hp₁, hp₂⟩ : t.1 0 < ε ∧ t.1 0 < ε₁ ∧ t.1 0 < ε₂ := by
            simpa [lt_min_iff] using hp
        · exact key (hc₂ (t, Sum.inl x) hp₂) (hc₁ (t, Sum.inl x) hp₁) (hlo (hc (t, x) hp₀).1)
            ((hEa _).trans (congrArg a (hc (t, x) hp₀).2))
        · exact key (hc₂ (t, Sum.inr x) hp₂) (hc₁ (t, Sum.inr x) hp₁) (hbK _) (hEb _)
      exists_outCollar := by
        obtain ⟨ε, hε, hc⟩ := h.exterior.exists_outCollar
        obtain ⟨-, -, ε₁, hε₁, hc₁⟩ := hχ
        obtain ⟨-, -, ε₂, hε₂, hc₂⟩ := hχ'
        refine ⟨min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), ?_⟩
        rintro ⟨t, x | x⟩ hp <;>
          obtain ⟨hp₀, hp₁, hp₂⟩ : t.1 0 < ε ∧ t.1 0 < ε₁ ∧ t.1 0 < ε₂ := by
            simpa [lt_min_iff] using hp
        · exact key (hc₂ (t, Sum.inl x) hp₂) (hc₁ (t, Sum.inl x) hp₁) (hlo (hc (t, x) hp₀).1)
            ((hEa _).trans (congrArg a (hc (t, x) hp₀).2))
        · exact key (hc₂ (t, Sum.inr x) hp₂) (hc₁ (t, Sum.inr x) hp₁) (hbK _) (hEb _)
      isLocalDiffeomorphAt := fun p hp => (hall p hp).1
      preservesAt := fun p hp => (hall p hp).2
      image_compl := eq_univ_of_forall fun y => by
        rcases hy : χ.symm y with p | q
        · obtain ⟨p', hp', rfl⟩ := (h.exterior.image_compl ▸ mem_univ p : p ∈ e '' Kᶜ)
          exact ⟨a' p', hlo hp', (hEa p').trans ((congrArg χ hy).symm.trans
            (χ.apply_symm_apply y))⟩
        · exact ⟨b' q, hbK q, (hEb q).trans ((congrArg χ hy).symm.trans (χ.apply_symm_apply y))⟩
      figure := by
        refine Prod.ext ?_ ?_
        · show _ '' {z ∈ U'.graph.figure.1 | z.1 ∈ (a' '' K)ᶜ} = _
          rw [hf₁', hf₁, ← congrArg Prod.fst hA, ← congrArg Prod.fst hB]
          exact (congrArg (Set.image _) (Set.ext fun _ => or_and_right)).trans (image_union _ _ _)
        · show _ '' {w ∈ U'.graph.figure.2 | ∀ q, w.1 q ∈ (a' '' K)ᶜ} = _
          rw [hf₂', hf₂, ← congrArg Prod.snd hA, ← congrArg Prod.snd hB]
          exact (congrArg (Set.image _) (Set.ext fun _ => or_and_right)).trans (image_union _ _ _) }
  · refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨hz, hzB⟩
      rcases hf₁' ▸ hz with ⟨z₀, h₀, rfl⟩ | ⟨z₀, -, rfl⟩
      · exact ⟨z₀, ⟨h₀, ha'.mem_set_image.1 hzB⟩, rfl⟩
      · obtain ⟨p, -, hp⟩ := hzB
        exact absurd (χ'.injective hp) Sum.inl_ne_inr
    · rintro ⟨z₀, ⟨h₀, hzB⟩, rfl⟩
      exact ⟨hf₁'.ge (Or.inl ⟨z₀, h₀, rfl⟩), mem_image_of_mem a' hzB⟩
    · rintro ⟨hw, hwB⟩
      rcases hf₂' ▸ hw with ⟨w₀, h₀, rfl⟩ | ⟨w₀, -, rfl⟩
      · exact ⟨w₀, ⟨h₀, fun q => ha'.mem_set_image.1 (hwB q)⟩, rfl⟩
      · obtain ⟨p, -, hp⟩ := hwB ⟨(0, 0), by simp [unitSquare, Prod.le_def]⟩
        exact absurd (χ'.injective hp) Sum.inl_ne_inr
    · rintro ⟨w₀, ⟨h₀, hwB⟩, rfl⟩
      exact ⟨hf₂'.ge (Or.inl ⟨w₀, h₀, rfl⟩), fun q => mem_image_of_mem a' (hwB q)⟩
  · rcases hf₂' ▸ hw with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, -, rfl⟩
    · exact Or.inl ⟨w₀, hw₀, rfl⟩
    · exact Or.inr fun q p _ he => Sum.inr_ne_inl (χ'.injective he)
  · obtain ⟨q, rfl⟩ := (hcases y).resolve_left hy
    rw [hEb] at hxy
    rcases hcases x with ⟨p, rfl⟩ | ⟨q', rfl⟩
    · rw [hEa] at hxy
      exact absurd (χ.injective hxy) Sum.inl_ne_inr
    · rw [hEb] at hxy
      rw [hb hxy]

end IsSphereCut

end DGGPR.DecoratedCobordism

end
