/-
Diffeomorphisms of bordisms straightened on the collars within their homotopy class.
-/
import Canon.Lemmas.StableMappingClass.Bridge.CollarGermIsotopy
import Mathlib.Topology.Homotopy.Basic

/-!
# Straightening on the collars up to homotopy

The diffeomorphism which carries one collar of an end to another can be chosen homotopic to the
identity relative to the end and to the complement of the second collar, since a germ of a collar
is the quotient of two diffeotopies.  So a diffeomorphism of bordisms which respects the
identifications of the boundary is homotopic relative to the boundary to one which respects the
collars.

## Main results

* `Manifold.exists_homotopicRel_comp_collar_eq`: uniqueness of collars up to homotopy;
* `BordismB.exists_homotopicRel_respects_collars`: straightening of a diffeomorphism of bordisms.
-/

open Set Filter Topology Function StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A homotopy relative to a set, composed with a map into its source. -/
theorem homotopicRel_comp_of_mapsTo {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f₀ f₁ : C(B, C)} {S : Set B} (h : f₀.HomotopicRel f₁ S) (g : C(A, B))
    {T : Set A} (hg : MapsTo g T S) : (f₀.comp g).HomotopicRel (f₁.comp g) T :=
  h.map fun F =>
    { toFun := fun p => F (p.1, g p.2)
      continuous_toFun :=
        F.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
      map_zero_left := fun _ => F.map_zero_left _
      map_one_left := fun _ => F.map_one_left _
      prop' := fun t _ ha => F.eq_fst t (hg ha) }

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]
  [T2Space N] {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  {c c' : EuclideanHalfSpace 1 × N → X}

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N] [IsManifold I 1 X] in
/-- The last stage of a diffeotopy of a collar is homotopic to the identity relative to the end
and to the complement of the collar. -/
theorem homotopicRel_collarMap (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hi : Injective c)
    {Φ : ℝ → (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
      (EuclideanHalfSpace 1 × N)} {R : ℝ} (hΦ : IsCollarIsotopy Φ R) :
    (ContinuousMap.id X).HomotopicRel
      ⟨_, (collarMapDiffeomorph hc hi (Φ 1) (hΦ.fix_far 1)).continuous⟩
      ((range c)ᶜ ∪ range fun x => c (halfLineMk 0, x)) :=
  ⟨{  toFun := fun p => collarMap c (Φ (p.1 : ℝ)) p.2
      continuous_toFun := (contMDiff_uncurry_collarMap hc hi hΦ).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun w => by
        change collarMap c (Φ 0) w = w
        rw [show (Φ 0 : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) = id from
          funext hΦ.zero, collarMap_id hi]
      map_one_left := fun _ => rfl
      prop' := fun t w hw => by
        rcases hw with hw | ⟨x, rfl⟩
        · exact collarMap_of_notMem_range hw _
        · change collarMap c (Φ (t : ℝ)) (c _) = c _
          rw [collarMap_apply hi, hΦ.fix_end] }⟩

/-- **Uniqueness of collars up to homotopy.**  Two collars of one end differ near it by a
diffeomorphism which is homotopic to the identity relative to the end and to the complement of
the second collar, and which preserves the orientations carried by the second collar. -/
theorem exists_homotopicRel_comp_collar_eq
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hcinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c') (hc'inj : Injective c')
    (h0 : ∀ x, c (halfLineMk 0, x) = c' (halfLineMk 0, x)) :
    ∃ (Φ : X ≃ₘ^∞⟮I, I⟯ X) (ε : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      (∀ (oX : Orientation I X) (oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)),
        oP.Preserves oX c' → oX.Preserves oX Φ) ∧
      (ContinuousMap.id X).HomotopicRel ⟨Φ, Φ.continuous⟩
        ((range c')ᶜ ∪ range fun x => c' (halfLineMk 0, x)) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨Diffeomorph.refl I X ∞, 1, one_pos, fun p => (hN.false p.2).elim,
      fun oX _ _ => Orientation.Preserves.id oX, ContinuousMap.HomotopicRel.refl _⟩
  -- the germ `c'⁻¹ ∘ c` and its inverse
  set g := fun p => Function.invFun c' (c p)
  set h := fun q => Function.invFun c (c' q)
  set U := c ⁻¹' range c'
  set V := c' ⁻¹' range c
  have hUo : IsOpen U := hc'.isOpen_range.preimage hc.contMDiff.continuous
  have hVo : IsOpen V := hc.isOpen_range.preimage hc'.contMDiff.continuous
  have hgs : ∀ p ∈ U, c' (g p) = c p := fun p hp => invFun_eq hp
  have hhs : ∀ q ∈ V, c (h q) = c' q := fun q hq => invFun_eq hq
  have hU0 : ∀ x, (halfLineMk 0, x) ∈ U := fun x => ⟨_, (h0 x).symm⟩
  have hV0 : ∀ x, (halfLineMk 0, x) ∈ V := fun x => ⟨_, h0 x⟩
  have hgloc : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p :=
    fun p hp => isLocalDiffeomorphAt_of_comp_left hc'inj (hc' (g p))
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hc p)
        ((hUo.eventually_mem hp).mono fun p' hp' => (hgs p' hp').symm))
  have hhloc : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q :=
    fun q hq => isLocalDiffeomorphAt_of_comp_left hcinj (hc (h q))
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hc' q)
        ((hVo.eventually_mem hq).mono fun q' hq' => (hhs q' hq').symm))
  obtain ⟨Φ, Ψ, ε, R, hε, hΦ, hΨ, hnear⟩ := exists_isCollarIsotopy_eq_germ hUo hVo hU0 hV0
    (fun p hp => hcinj ((hhs _ ⟨p, (hgs p hp).symm⟩).trans (hgs p hp)))
    (fun q hq => hc'inj ((hgs _ ⟨q, (hhs q hq).symm⟩).trans (hhs q hq))) hgloc hhloc
    fun x => hc'inj ((hgs _ (hU0 x)).trans (h0 x))
  obtain ⟨δ, hδ, hδU⟩ := exists_forall_halfLineCoord_lt_mem hUo hU0
  set A := collarMapDiffeomorph hc' hc'inj (Ψ 1) (hΨ.fix_far 1)
  set B := collarMapDiffeomorph hc' hc'inj (Φ 1) (hΦ.fix_far 1)
  refine ⟨A.trans B.symm, min ε δ, lt_min hε hδ, fun p hp => ?_, fun oX oP hP =>
    (Orientation.preserves_collarMapDiffeomorph hc' hc'inj hP (Ψ 1) _).diffeomorph_trans
      (Orientation.preserves_collarMapDiffeomorph hc' hc'inj hP (Φ 1) _).diffeomorph_symm, ?_⟩
  · refine B.toEquiv.symm_apply_eq.2 ?_
    change collarMap c' (Ψ 1) (c p) = collarMap c' (Φ 1) (c' p)
    rw [← hgs p (hδU p (hp.trans_le (min_le_right _ _))), collarMap_apply hc'inj,
      collarMap_apply hc'inj, hnear p (hp.trans_le (min_le_left _ _))]
  · have hA := (homotopicRel_collarMap hc' hc'inj hΨ).comp_continuousMap
      ⟨B.symm, B.symm.continuous⟩
    have hB := (homotopicRel_collarMap hc' hc'inj hΦ).comp_continuousMap
      ⟨B.symm, B.symm.continuous⟩
    have hid : (⟨B.symm, B.symm.continuous⟩ : C(X, X)).comp ⟨B, B.continuous⟩ =
        ContinuousMap.id X := ContinuousMap.ext B.symm_apply_apply
    rw [hid] at hB
    exact hB.symm.trans hA

end Manifold

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}

/-- **Straightening on the collars.**  A diffeomorphism of bordisms which respects the
identifications of the boundary is homotopic relative to the boundary to one which carries collar
to collar near the boundary, preserving the orientation. -/
theorem exists_homotopicRel_respects_collars
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hin : ∀ x, ψ (W.inCollar (Manifold.halfLineMk 0, x)) =
      W'.inCollar (Manifold.halfLineMk 0, x))
    (hout : ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
      W'.outCollar (Manifold.halfLineMk 0, y)) :
    ∃ (φ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier) (ε : ℝ),
      W.orientation.Preserves W'.orientation φ ∧ 0 < ε ∧
      (∀ p, p.1.1 0 < ε → φ (W.inCollar p) = W'.inCollar p) ∧
      (∀ p, p.1.1 0 < ε → φ (W.outCollar p) = W'.outCollar p) ∧
      (⟨ψ, ψ.continuous⟩ : C(W.carrier, W'.carrier)).HomotopicRel ⟨φ, φ.continuous⟩
        ((𝓡∂ (m + 1)).boundary W.carrier) := by
  obtain ⟨Φ₁, ε₁, hε₁, hΦ₁, hΦ₁o, hΦ₁h⟩ := Manifold.exists_homotopicRel_comp_collar_eq
    (c := ψ ∘ W.inCollar) (c' := W'.inCollar)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (W.isLocalDiffeomorph_inCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_inCollar) W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    hin
  have hout₁ : ∀ y, Φ₁ (ψ (W.outCollar (Manifold.halfLineMk 0, y))) =
      W'.outCollar (Manifold.halfLineMk 0, y) := fun y => by
    rw [hout y]
    exact (hΦ₁h.fst_eq_snd (.inl fun ⟨p, hp⟩ => W'.inCollar_ne_outCollar p _ hp)).symm
  obtain ⟨Φ₂, ε₂, hε₂, hΦ₂, hΦ₂o, hΦ₂h⟩ := Manifold.exists_homotopicRel_comp_collar_eq
    (c := Φ₁ ∘ ψ ∘ W.outCollar) (c' := W'.outCollar)
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
        (W.isLocalDiffeomorph_outCollar p) (ψ.isLocalDiffeomorph _)) (Φ₁.isLocalDiffeomorph _))
    (Φ₁.injective.comp (ψ.injective.comp W.injective_outCollar))
    W'.isLocalDiffeomorph_outCollar W'.injective_outCollar hout₁
  refine ⟨ψ.trans (Φ₁.trans Φ₂), min ε₁ ε₂, hψ.diffeomorph_trans
    ((hΦ₁o _ _ W'.preserves_inCollar).diffeomorph_trans
      (hΦ₂o _ _ (Manifold.Orientation.neg_preserves_iff.2 W'.reverses_outCollar))),
    lt_min hε₁ hε₂, fun p hp => ?_, fun p hp => hΦ₂ p (hp.trans_le (min_le_right _ _)), ?_⟩
  · change Φ₂ (Φ₁ (ψ (W.inCollar p))) = W'.inCollar p
    rw [show Φ₁ (ψ (W.inCollar p)) = W'.inCollar p from hΦ₁ p (hp.trans_le (min_le_left _ _))]
    exact (hΦ₂h.fst_eq_snd (.inl fun ⟨q, hq⟩ => W'.inCollar_ne_outCollar p q hq.symm)).symm
  have hb : MapsTo ψ ((𝓡∂ (m + 1)).boundary W.carrier)
      (((range W'.inCollar)ᶜ ∪ range fun x => W'.inCollar (Manifold.halfLineMk 0, x)) ∩
        ((range W'.outCollar)ᶜ ∪ range fun y => W'.outCollar (Manifold.halfLineMk 0, y))) := by
    rw [W.boundary_eq]
    rintro _ (⟨⟨t, z⟩, hp, rfl⟩ | ⟨⟨t, z⟩, hp, rfl⟩) <;>
      obtain rfl : t = Manifold.halfLineMk 0 :=
        (Manifold.halfLineMk_coord t).symm.trans (congrArg _ hp)
    · rw [hin]
      exact ⟨.inr ⟨_, rfl⟩, .inl fun ⟨q, hq⟩ => W'.inCollar_ne_outCollar _ q hq.symm⟩
    · rw [hout]
      exact ⟨.inl fun ⟨q, hq⟩ => W'.inCollar_ne_outCollar q _ hq, .inr ⟨_, rfl⟩⟩
  have h₁ := Manifold.homotopicRel_comp_of_mapsTo hΦ₁h ⟨ψ, ψ.continuous⟩
    fun x hx => (hb hx).1
  have h₂ := Manifold.homotopicRel_comp_of_mapsTo hΦ₂h
    ((⟨Φ₁, Φ₁.continuous⟩ : C(W'.carrier, W'.carrier)).comp ⟨ψ, ψ.continuous⟩)
    (T := (𝓡∂ (m + 1)).boundary W.carrier) fun x hx => by
      change Φ₁ (ψ x) ∈ _
      rw [show Φ₁ (ψ x) = ψ x from (hΦ₁h.fst_eq_snd (hb hx).1).symm]
      exact (hb hx).2
  exact h₁.trans h₂

end BordismB

end
