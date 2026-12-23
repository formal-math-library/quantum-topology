/-
Uniqueness of collars for bordisms between bordisms with ends.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoPseudoIsotopy
import Canon.Lemmas.Manifold.CollarUniqueCorners

/-!
# Uniqueness of collars, for bordisms between bordisms with corners

The relation `TwoBordism.Equiv` asks a diffeomorphism to respect the four collars near the
boundary.  It holds as soon as some diffeomorphism is compatible with the identifications of the
four faces, whatever it does to the collars: so it is diffeomorphism relative to the boundary, and
the choice of collars plays no part, also at the corners.

The collars of the source and of the target are straightened first, by a diffeomorphism fixing
the boundary pointwise (`Manifold.exists_diffeomorph_comp_collar_eq_of_boundary`).  Then the
collars of the sides agree with the given ones near the ends of the cylinders, by the
compatibility at the corners, and are straightened by diffeomorphisms which are the identity near
the source and the target.

## Main results

* `Unoriented.BordismB.TwoBordism.equiv_of_faces`: equivalence from agreement on the faces.
* `Unoriented.BordismB.TwoBordism.equiv_iff_exists_faces`: `Equiv` is diffeomorphism compatible
  with the identifications of the four faces.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}

namespace TwoBordism

/-- A second collar of the side over `M`, which agrees with the collar of `W` on the side and
near the ends of the cylinder, is carried to it by a diffeomorphism of `W` which fixes the collar
of the side over `N`, and the collars of the source and of the target near the boundary. -/
theorem exists_diffeomorph_straighten_inCollar (W : TwoBordism S T)
    {c : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c)
    (hcinj : Injective c) (h0 : ∀ x, c (halfLineMk 0, x) = W.inCollar (halfLineMk 0, x))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hin : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier),
      t.1 0 < ε₀ → p.1.1 0 < ε₀ →
      c (t, (BordismB.cylinder M).inCollar p) = W.inCollar (t, (BordismB.cylinder M).inCollar p))
    (hout : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × M.carrier),
      t.1 0 < ε₀ → p.1.1 0 < ε₀ → c (t, (BordismB.cylinder M).outCollar p) =
        W.inCollar (t, (BordismB.cylinder M).outCollar p)) :
    ∃ (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier)
      (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        e (W.sourceCollar p) = W.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
        e (W.targetCollar p) = W.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        e (c p) = W.inCollar p) ∧
      ∀ p, e (W.outCollar p) = W.outCollar p := by
  set B : Set (BordismB.cylinder M).carrier :=
    (BordismB.cylinder M).inCollar '' {p | p.1.1 0 < ε₀} ∪
      (BordismB.cylinder M).outCollar '' {p | p.1.1 0 < ε₀} with hBdef
  have hB : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.2 ∈ B →
      halfLineCoord p.1 < ε₀ → c p = W.inCollar p := by
    rintro ⟨t, y⟩ hy ht
    rcases hy with ⟨p, hp, hpy⟩ | ⟨p, hp, hpy⟩
    · rw [← show _ = y from hpy]
      exact hin t p ht hp
    · rw [← show _ = y from hpy]
      exact hout t p ht hp
  obtain ⟨Γ, ε, R, hε, hnear, hfar, hfix⟩ :=
    exists_collar_transition hc hcinj W.isLocalDiffeomorph_inCollar W.injective_inCollar h0 hε₀ hB
  obtain ⟨δ, hδ, hends⟩ := W.collarConj_shrunkCollar_inCollar_of_ends
  have hs : ∀ q, Γ q = q → Γ.symm q = q := fun q hq => by
    conv_lhs => rw [← hq]
    exact Γ.symm_apply_apply q
  have hfix0 : ∀ x, Γ (halfLineMk 0, x) = (halfLineMk 0, x) := fun x =>
    W.injective_inCollar ((hnear _ (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact hε)).trans (h0 x))
  have hinj : Injective (shrunkCollar W.inCollar δ) :=
    injective_shrunkCollar W.injective_inCollar hδ
  -- below some level the transition stays below the height of the cut
  obtain ⟨ε₁, hε₁, hlow⟩ := exists_forall_halfLineCoord_lt_mem
    (O := Γ ⁻¹' {q | halfLineCoord q.1 < δ / 4})
    ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).preimage
      Γ.contMDiff.continuous)
    (fun x => by
      rw [mem_preimage, hfix0]
      change halfLineCoord (halfLineMk 0) < δ / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith)
  obtain ⟨hsrc, htgt⟩ := hends δ hδ le_rfl Γ.symm ε₀
    (fun t p hp => hs _ (hfix _ (Or.inl ⟨p, hp, rfl⟩)))
    (fun t p hp => hs _ (hfix _ (Or.inr ⟨p, hp, rfl⟩)))
  let e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier :=
    collarConjDiffeomorph (isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ) hinj
      Γ.symm.contMDiff Γ.contMDiff (R := R) (fun q hq => hs q (hfar q hq)) hfar
      Γ.symm_apply_apply Γ.apply_symm_apply
  have he : ∀ w, e w = collarConj (shrunkCollar W.inCollar δ) Γ.symm w := fun _ => rfl
  refine ⟨e, min (min ε₀ δ) (min (min ε ε₁) (δ / 4)),
    lt_min (lt_min hε₀ hδ) (lt_min (lt_min hε hε₁) (by linarith)),
    fun p hp => (he _).trans (hsrc p (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p hp => (he _).trans (htgt p (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p hp => ?_, fun p => ?_⟩
  · have hp' := lt_of_lt_of_le hp (min_le_right _ _)
    have hΓp : (Γ p).1.1 0 < δ / 4 :=
      hlow p (lt_of_lt_of_le hp' ((min_le_left _ _).trans (min_le_right _ _)))
    rw [he, ← hnear p (lt_of_lt_of_le hp' ((min_le_left _ _).trans (min_le_left _ _))),
      ← shrunkCollar_of_lt (c := W.inCollar) hδ hΓp, collarConj_apply hinj, Γ.symm_apply_apply,
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp' (min_le_right _ _))]
  · rw [he]
    refine collarConj_of_notMem_range ?_ _
    rintro ⟨q, hq⟩
    exact W.inCollar_ne_outCollar _ p hq

/-- A second collar of the side over `N`, which agrees with the collar of `W` on the side and
near the ends of the cylinder, is carried to it by a diffeomorphism of `W` which fixes the collar
of the side over `M`, and the collars of the source and of the target near the boundary. -/
theorem exists_diffeomorph_straighten_outCollar (W : TwoBordism S T)
    {c : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c)
    (hcinj : Injective c) (h0 : ∀ x, c (halfLineMk 0, x) = W.outCollar (halfLineMk 0, x))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hin : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier),
      t.1 0 < ε₀ → p.1.1 0 < ε₀ →
      c (t, (BordismB.cylinder N).inCollar p) = W.outCollar (t, (BordismB.cylinder N).inCollar p))
    (hout : ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × N.carrier),
      t.1 0 < ε₀ → p.1.1 0 < ε₀ → c (t, (BordismB.cylinder N).outCollar p) =
        W.outCollar (t, (BordismB.cylinder N).outCollar p)) :
    ∃ (e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier)
      (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        e (W.sourceCollar p) = W.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
        e (W.targetCollar p) = W.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        e (c p) = W.outCollar p) ∧
      ∀ p, e (W.inCollar p) = W.inCollar p := by
  set B : Set (BordismB.cylinder N).carrier :=
    (BordismB.cylinder N).inCollar '' {p | p.1.1 0 < ε₀} ∪
      (BordismB.cylinder N).outCollar '' {p | p.1.1 0 < ε₀} with hBdef
  have hB : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.2 ∈ B →
      halfLineCoord p.1 < ε₀ → c p = W.outCollar p := by
    rintro ⟨t, y⟩ hy ht
    rcases hy with ⟨p, hp, hpy⟩ | ⟨p, hp, hpy⟩
    · rw [← show _ = y from hpy]
      exact hin t p ht hp
    · rw [← show _ = y from hpy]
      exact hout t p ht hp
  obtain ⟨Γ, ε, R, hε, hnear, hfar, hfix⟩ :=
    exists_collar_transition hc hcinj W.isLocalDiffeomorph_outCollar W.injective_outCollar h0 hε₀
      hB
  obtain ⟨δ, hδ, hends⟩ := W.collarConj_shrunkCollar_outCollar_of_ends
  have hs : ∀ q, Γ q = q → Γ.symm q = q := fun q hq => by
    conv_lhs => rw [← hq]
    exact Γ.symm_apply_apply q
  have hfix0 : ∀ x, Γ (halfLineMk 0, x) = (halfLineMk 0, x) := fun x =>
    W.injective_outCollar ((hnear _ (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact hε)).trans (h0 x))
  have hinj : Injective (shrunkCollar W.outCollar δ) :=
    injective_shrunkCollar W.injective_outCollar hδ
  obtain ⟨ε₁, hε₁, hlow⟩ := exists_forall_halfLineCoord_lt_mem
    (O := Γ ⁻¹' {q | halfLineCoord q.1 < δ / 4})
    ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).preimage
      Γ.contMDiff.continuous)
    (fun x => by
      rw [mem_preimage, hfix0]
      change halfLineCoord (halfLineMk 0) < δ / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      linarith)
  obtain ⟨hsrc, htgt⟩ := hends δ hδ le_rfl Γ.symm ε₀
    (fun t p hp => hs _ (hfix _ (Or.inl ⟨p, hp, rfl⟩)))
    (fun t p hp => hs _ (hfix _ (Or.inr ⟨p, hp, rfl⟩)))
  let e : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier :=
    collarConjDiffeomorph (isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ) hinj
      Γ.symm.contMDiff Γ.contMDiff (R := R) (fun q hq => hs q (hfar q hq)) hfar
      Γ.symm_apply_apply Γ.apply_symm_apply
  have he : ∀ w, e w = collarConj (shrunkCollar W.outCollar δ) Γ.symm w := fun _ => rfl
  refine ⟨e, min (min ε₀ δ) (min (min ε ε₁) (δ / 4)),
    lt_min (lt_min hε₀ hδ) (lt_min (lt_min hε hε₁) (by linarith)),
    fun p hp => (he _).trans (hsrc p (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p hp => (he _).trans (htgt p (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p hp => ?_, fun p => ?_⟩
  · have hp' := lt_of_lt_of_le hp (min_le_right _ _)
    have hΓp : (Γ p).1.1 0 < δ / 4 :=
      hlow p (lt_of_lt_of_le hp' ((min_le_left _ _).trans (min_le_right _ _)))
    rw [he, ← hnear p (lt_of_lt_of_le hp' ((min_le_left _ _).trans (min_le_left _ _))),
      ← shrunkCollar_of_lt (c := W.outCollar) hδ hΓp, collarConj_apply hinj, Γ.symm_apply_apply,
      shrunkCollar_of_lt hδ (lt_of_lt_of_le hp' (min_le_right _ _))]
  · rw [he]
    refine collarConj_of_notMem_range ?_ _
    rintro ⟨q, hq⟩
    exact W.inCollar_ne_outCollar p _ hq.symm

/-- The point of the boundary of a bordism over an end of `M` or of `N`. -/
theorem exists_end_of_mem_boundary (S : BordismB M N) {y : S.carrier}
    (hy : y ∈ (𝓡∂ (m + 1)).boundary S.carrier) :
    (∃ x, y = S.inCollar (halfLineMk 0, x)) ∨ ∃ x, y = S.outCollar (halfLineMk 0, x) := by
  rw [← S.range_boundaryMap] at hy
  obtain ⟨x | x, rfl⟩ := hy
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

/-- **Bordisms between bordisms are equivalent as soon as they are diffeomorphic compatibly with
the identifications of the four faces**, corners or not: the choice of collars plays no part. -/
theorem equiv_of_faces {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (hs : ∀ p : S.carrier, ψ (W.sourceCollar (halfLineMk 0, p)) =
      W'.sourceCollar (halfLineMk 0, p))
    (ht : ∀ q : T.carrier, ψ (W.targetCollar (halfLineMk 0, q)) =
      W'.targetCollar (halfLineMk 0, q))
    (hi : ∀ c : (BordismB.cylinder M).carrier, ψ (W.inCollar (halfLineMk 0, c)) =
      W'.inCollar (halfLineMk 0, c))
    (ho : ∀ c : (BordismB.cylinder N).carrier, ψ (W.outCollar (halfLineMk 0, c)) =
      W'.outCollar (halfLineMk 0, c)) : W.Equiv W' := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have h0lt : ∀ {a : ℝ}, 0 < a → (halfLineMk 0).1 0 < a := fun {a} ha => by
    change halfLineCoord (halfLineMk 0) < a
    rwa [hzero]
  have hcl : ∀ {A : Type} [TopologicalSpace A]
      [ChartedSpace (EuclideanHalfSpace (m + 1)) A]
      {c : EuclideanHalfSpace 1 × A → W.carrier} (e : W.carrier
        ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ c →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (e ∘ c) :=
    fun e hc p => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W'.carrier (hc p)
      (e.isLocalDiffeomorph _)
  obtain ⟨a₁, ha₁, hSi⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨a₂, ha₂, hSo⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨a₃, ha₃, hTi⟩ := W.exists_targetCollar_inCollar
  obtain ⟨a₄, ha₄, hTo⟩ := W.exists_targetCollar_outCollar
  obtain ⟨b₁, hb₁, hSi'⟩ := W'.exists_sourceCollar_inCollar
  obtain ⟨b₂, hb₂, hSo'⟩ := W'.exists_sourceCollar_outCollar
  obtain ⟨b₃, hb₃, hTi'⟩ := W'.exists_targetCollar_inCollar
  obtain ⟨b₄, hb₄, hTo'⟩ := W'.exists_targetCollar_outCollar
  -- a level below all eight
  obtain ⟨a, ha, haa, hab⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ min (min a₁ a₂) (min a₃ a₄) ∧
      a ≤ min (min b₁ b₂) (min b₃ b₄) :=
    ⟨min (min (min a₁ a₂) (min a₃ a₄)) (min (min b₁ b₂) (min b₃ b₄)),
      lt_min (lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄))
        (lt_min (lt_min hb₁ hb₂) (lt_min hb₃ hb₄)), min_le_left _ _, min_le_right _ _⟩
  simp only [le_min_iff] at haa hab
  obtain ⟨⟨haa₁, haa₂⟩, haa₃, haa₄⟩ := haa
  obtain ⟨⟨hab₁, hab₂⟩, hab₃, hab₄⟩ := hab
  -- the collar of the source
  obtain ⟨e₁, ε₁, hε₁, he₁, -, he₁bd⟩ := exists_diffeomorph_comp_collar_eq_of_boundary
    (c := ψ ∘ W.sourceCollar) (c' := W'.sourceCollar) (hcl ψ W.isLocalDiffeomorph_sourceCollar)
    (ψ.injective.comp W.injective_sourceCollar) W'.isLocalDiffeomorph_sourceCollar
    W'.injective_sourceCollar hs ha (by
      rintro ⟨s, y⟩ hy hsa
      have hs' : s.1 0 < a := hsa
      rcases exists_end_of_mem_boundary S hy with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [show y = _ from hx]
        change ψ (W.sourceCollar _) = _
        rw [hSi s _ x (hs'.trans_le haa₁) (h0lt ha₁), hi,
          hSi' s _ x (hs'.trans_le hab₁) (h0lt hb₁)]
      · rw [show y = _ from hx]
        change ψ (W.sourceCollar _) = _
        rw [hSo s _ x (hs'.trans_le haa₂) (h0lt ha₂), ho,
          hSo' s _ x (hs'.trans_le hab₂) (h0lt hb₂)])
  have hbdT : ∀ q, W'.targetCollar (halfLineMk 0, q) ∈
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W'.carrier := fun q => by
    rw [W'.boundary_eq_union_range]
    exact Or.inl (Or.inr ⟨q, rfl⟩)
  have hbdI : ∀ c, W'.inCollar (halfLineMk 0, c) ∈
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W'.carrier := fun c => by
    rw [W'.boundary_eq_union_range]
    exact Or.inr (Or.inl ⟨c, rfl⟩)
  have hbdO : ∀ c, W'.outCollar (halfLineMk 0, c) ∈
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W'.carrier := fun c => by
    rw [W'.boundary_eq_union_range]
    exact Or.inr (Or.inr ⟨c, rfl⟩)
  let ψ₁ := ψ.trans e₁
  have ht₁ : ∀ q, ψ₁ (W.targetCollar (halfLineMk 0, q)) = W'.targetCollar (halfLineMk 0, q) :=
    fun q => by
      change e₁ (ψ _) = _
      rw [ht, he₁bd _ (hbdT q)]
  have hi₁ : ∀ c, ψ₁ (W.inCollar (halfLineMk 0, c)) = W'.inCollar (halfLineMk 0, c) :=
    fun c => by
      change e₁ (ψ _) = _
      rw [hi, he₁bd _ (hbdI c)]
  have ho₁ : ∀ c, ψ₁ (W.outCollar (halfLineMk 0, c)) = W'.outCollar (halfLineMk 0, c) :=
    fun c => by
      change e₁ (ψ _) = _
      rw [ho, he₁bd _ (hbdO c)]
  -- the collar of the target
  obtain ⟨e₂, ε₂, hε₂, he₂, he₂out, he₂bd⟩ := exists_diffeomorph_comp_collar_eq_of_boundary
    (c := ψ₁ ∘ W.targetCollar) (c' := W'.targetCollar) (hcl ψ₁ W.isLocalDiffeomorph_targetCollar)
    (ψ₁.injective.comp W.injective_targetCollar) W'.isLocalDiffeomorph_targetCollar
    W'.injective_targetCollar ht₁ ha (by
      rintro ⟨s, y⟩ hy hsa
      have hs' : s.1 0 < a := hsa
      rcases exists_end_of_mem_boundary T hy with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [show y = _ from hx]
        change ψ₁ (W.targetCollar _) = _
        rw [hTi s _ x (hs'.trans_le haa₃) (h0lt ha₃), hi₁,
          hTi' s _ x (hs'.trans_le hab₃) (h0lt hb₃)]
      · rw [show y = _ from hx]
        change ψ₁ (W.targetCollar _) = _
        rw [hTo s _ x (hs'.trans_le haa₄) (h0lt ha₄), ho₁,
          hTo' s _ x (hs'.trans_le hab₄) (h0lt hb₄)])
  let ψ₂ := ψ₁.trans e₂
  set ε := min a (min ε₁ ε₂) with hεdef
  have hε : 0 < ε := lt_min ha (lt_min hε₁ hε₂)
  have hs₂ : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ₂ (W.sourceCollar p) = W'.sourceCollar p := fun p hp => by
    change e₂ (e₁ (ψ (W.sourceCollar p))) = _
    have h := he₁ p (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)))
    rw [comp_apply] at h
    rw [h]
    exact he₂out _ fun hr =>
      disjoint_left.1 W'.disjoint_range_sourceCollar_targetCollar ⟨p, rfl⟩ hr
  have ht₂ : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ₂ (W.targetCollar p) = W'.targetCollar p := fun p hp =>
    he₂ p (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _)))
  have hi₂ : ∀ c, ψ₂ (W.inCollar (halfLineMk 0, c)) = W'.inCollar (halfLineMk 0, c) :=
    fun c => by
      change e₂ (ψ₁ _) = _
      rw [hi₁, he₂bd _ (hbdI c)]
  have ho₂ : ∀ c, ψ₂ (W.outCollar (halfLineMk 0, c)) = W'.outCollar (halfLineMk 0, c) :=
    fun c => by
      change e₂ (ψ₁ _) = _
      rw [ho₁, he₂bd _ (hbdO c)]
  have hεa : ε ≤ a := min_le_left _ _
  -- the collar of the side over `M`
  obtain ⟨e₃, ε₃, hε₃, he₃s, he₃t, he₃, he₃o⟩ := W'.exists_diffeomorph_straighten_inCollar
    (c := ψ₂ ∘ W.inCollar) (hcl ψ₂ W.isLocalDiffeomorph_inCollar)
    (ψ₂.injective.comp W.injective_inCollar) hi₂ hε
    (fun t p htε hpε => by
      obtain ⟨s, x⟩ := p
      change ψ₂ (W.inCollar _) = _
      rw [← hSi s t x ((hpε.trans_le hεa).trans_le haa₁) ((htε.trans_le hεa).trans_le haa₁),
        hs₂ _ hpε, hSi' s t x ((hpε.trans_le hεa).trans_le hab₁)
          ((htε.trans_le hεa).trans_le hab₁)])
    (fun t p htε hpε => by
      obtain ⟨s, x⟩ := p
      change ψ₂ (W.inCollar _) = _
      rw [← hTi s t x ((hpε.trans_le hεa).trans_le haa₃) ((htε.trans_le hεa).trans_le haa₃),
        ht₂ _ hpε, hTi' s t x ((hpε.trans_le hεa).trans_le hab₃)
          ((htε.trans_le hεa).trans_le hab₃)])
  let ψ₃ := ψ₂.trans e₃
  set η := min ε ε₃ with hηdef
  have hη : 0 < η := lt_min hε hε₃
  have hs₃ : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < η →
      ψ₃ (W.sourceCollar p) = W'.sourceCollar p := fun p hp => by
    change e₃ (ψ₂ _) = _
    rw [hs₂ p (lt_of_lt_of_le hp (min_le_left _ _)), he₃s p (lt_of_lt_of_le hp (min_le_right _ _))]
  have ht₃ : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < η →
      ψ₃ (W.targetCollar p) = W'.targetCollar p := fun p hp => by
    change e₃ (ψ₂ _) = _
    rw [ht₂ p (lt_of_lt_of_le hp (min_le_left _ _)), he₃t p (lt_of_lt_of_le hp (min_le_right _ _))]
  have ho₃ : ∀ c, ψ₃ (W.outCollar (halfLineMk 0, c)) = W'.outCollar (halfLineMk 0, c) :=
    fun c => by
      change e₃ (ψ₂ _) = _
      rw [ho₂, he₃o]
  have hηa : η ≤ a := (min_le_left _ _).trans hεa
  -- the collar of the side over `N`
  obtain ⟨e₄, ε₄, hε₄, he₄s, he₄t, he₄, he₄i⟩ := W'.exists_diffeomorph_straighten_outCollar
    (c := ψ₃ ∘ W.outCollar) (hcl ψ₃ W.isLocalDiffeomorph_outCollar)
    (ψ₃.injective.comp W.injective_outCollar) ho₃ hη
    (fun t p htη hpη => by
      obtain ⟨s, x⟩ := p
      change ψ₃ (W.outCollar _) = _
      rw [← hSo s t x ((hpη.trans_le hηa).trans_le haa₂) ((htη.trans_le hηa).trans_le haa₂),
        hs₃ _ hpη, hSo' s t x ((hpη.trans_le hηa).trans_le hab₂)
          ((htη.trans_le hηa).trans_le hab₂)])
    (fun t p htη hpη => by
      obtain ⟨s, x⟩ := p
      change ψ₃ (W.outCollar _) = _
      rw [← hTo s t x ((hpη.trans_le hηa).trans_le haa₄) ((htη.trans_le hηa).trans_le haa₄),
        ht₃ _ hpη, hTo' s t x ((hpη.trans_le hηa).trans_le hab₄)
          ((htη.trans_le hηa).trans_le hab₄)])
  refine ⟨ψ₃.trans e₄, min η ε₄, lt_min hη hε₄, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => he₄ p (lt_of_lt_of_le hp (min_le_right _ _))⟩
  · change e₄ (ψ₃ _) = _
    rw [hs₃ p (lt_of_lt_of_le hp (min_le_left _ _)), he₄s p (lt_of_lt_of_le hp (min_le_right _ _))]
  · change e₄ (ψ₃ _) = _
    rw [ht₃ p (lt_of_lt_of_le hp (min_le_left _ _)), he₄t p (lt_of_lt_of_le hp (min_le_right _ _))]
  · change e₄ (e₃ (ψ₂ (W.inCollar p))) = _
    have h := he₃ p (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _)))
    rw [comp_apply] at h
    rw [h, he₄i]

/-- Two bordisms between bordisms are equivalent exactly when some diffeomorphism between them
is compatible with the identifications of the four faces: the collars play no part. -/
theorem equiv_iff_exists_faces {W W' : TwoBordism S T} :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
      (∀ p : S.carrier, ψ (W.sourceCollar (halfLineMk 0, p)) =
        W'.sourceCollar (halfLineMk 0, p)) ∧
      (∀ q : T.carrier, ψ (W.targetCollar (halfLineMk 0, q)) =
        W'.targetCollar (halfLineMk 0, q)) ∧
      (∀ c : (BordismB.cylinder M).carrier, ψ (W.inCollar (halfLineMk 0, c)) =
        W'.inCollar (halfLineMk 0, c)) ∧
      ∀ c : (BordismB.cylinder N).carrier, ψ (W.outCollar (halfLineMk 0, c)) =
        W'.outCollar (halfLineMk 0, c) := by
  constructor
  · rintro ⟨ψ, ε, hε, hs, ht, hi, ho⟩
    have h0 : (halfLineMk 0).1 0 < ε := by
      change halfLineCoord (halfLineMk 0) < ε
      rwa [halfLineCoord_mk_of_nonneg le_rfl]
    exact ⟨ψ, fun p => hs _ h0, fun q => ht _ h0, fun c => hi _ h0, fun c => ho _ h0⟩
  · rintro ⟨ψ, hs, ht, hi, ho⟩
    exact equiv_of_faces ψ hs ht hi ho

end TwoBordism

end BordismB

end

end Unoriented
