/-
The stabiliser of the class of a separating curve, on a closed oriented surface.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Genus
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Invariant
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Reversing
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.SideSystem
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.TransverseSide
import Canon.Surface.Wajnryb.Proofs.Stabiliser.CurveAction
import Canon.Surface.Wajnryb.Proofs.Twists.Generation

/-!
# The stabiliser of the class of a separating curve

On a closed oriented surface let a curve have on each side a system of curves whose twists lie in
a subgroup, together with its own twist and, if the two sides have one genus, one class fixing
that of the curve no representative of which keeps both sides.  Then the subgroup holds every
class of homeomorphisms fixing the class of the curve.

Route: on a diffeomorphic model the systems are made transverse, keeping that the first curve and
its parallel separate; so they give the twists of the two capped sides, and the class is that of a
diffeomorphism carrying the curve to one freely homotopic to it.

## Main definitions

* `BordismPresentation.Separating.IsSideSystem Sg K γ A a c y`: a system on a side.

## Main results

* `BordismPresentation.Separating.mem_of_smul_eq`: the stabiliser.
-/

noncomputable section

open Set Function Surface
open scoped Manifold ContDiff
open Canon.Band renaming twistClass → bandClass

namespace BordismPresentation.Separating

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- The curves `c`, in Humphries' pattern of genus `a`, and `y`, which crosses `c 2` once, lie in
the part `A` beside the curve `γ`, have twists in `K`, and `c 1` and `y` separate `γ` from the
rest. -/
structure IsSideSystem (Sg : ClosedOriented S g)
    (K : Subgroup (HomeoMod Sg.orientation (∅ : Set S))) (γ A : Set S) (a : ℕ) (c : ℕ → Set S)
    (y : Set S) : Prop where
  /-- The curves lie on the side. -/
  subset : ∀ i ∈ humphriesIndices a, c i ⊆ A
  /-- The further curve lies on the side. -/
  subset_extra : y ⊆ A
  /-- The pairs of the pattern cross once. -/
  crossOnce : ∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, humphriesMeets i j →
    CrossOnce (c i) (c j)
  /-- The other pairs are disjoint. -/
  disjoint : ∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, i ≠ j → ¬ humphriesMeets i j →
    Disjoint (c i) (c j)
  /-- The further curve crosses the second once. -/
  crossOnce_extra : CrossOnce y (c 2)
  /-- It misses the others. -/
  disjoint_extra : ∀ i ∈ humphriesIndices a, i ≠ 2 → Disjoint y (c i)
  /-- The twists are in the subgroup. -/
  twist : ∀ i ∈ humphriesIndices a, ∃ τ, IsDehnTwist Sg.orientation ∅ (c i) τ ∧
    toHomeoMod Sg.orientation τ ∈ K
  /-- The twist about the further curve is in the subgroup. -/
  twist_extra : ∃ τ, IsDehnTwist Sg.orientation ∅ y τ ∧ toHomeoMod Sg.orientation τ ∈ K
  /-- The two parallels separate the curve from the rest. -/
  separates : 2 ≤ a → ∀ W : Set S, IsPreconnected W → (W ∩ γ).Nonempty →
    ∀ i ∈ humphriesIndices a, i ≠ 1 → i ≠ 2 → (W ∩ c i).Nonempty → (W ∩ (c 1 ∪ y)).Nonempty

variable {Sg : ClosedOriented S g} {K : Subgroup (HomeoMod Sg.orientation (∅ : Set S))}
  {M : Canon.ClosedOrientedManifold 2} {Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier}
  (hΦ : Sg.orientation.Preserves (Manifold.Orientation.ofOther M.orientation) Φ)

/-- The subgroup of the model corresponding to a subgroup of classes of homeomorphisms. -/
def modelGroup (K : Subgroup (HomeoMod Sg.orientation (∅ : Set S))) :
    Subgroup (Canon.MappingClassGroup M.orientation (∅ : Set M.carrier)) :=
  K.comap ((toHomeoMod Sg.orientation).comp
    (modEquivOtherOfDiffeomorph Φ hΦ).symm.toMonoidHom)

/-- A twist of the subgroup gives a curve of the model, the twists about all the curves of whose
class are in the corresponding subgroup. -/
theorem exists_curve_model {s : Set S}
    (h : ∃ τ, IsDehnTwist Sg.orientation ∅ s τ ∧ toHomeoMod Sg.orientation τ ∈ K) :
    ∃ d : Canon.SimpleClosedCurve (𝓡 2) M.carrier, d.range = Φ '' s ∧
      ∀ x : Canon.SimpleClosedCurve (𝓡 2) M.carrier, x.curveClass = d.curveClass →
        ∀ (b : ℝ × ℝ → M.carrier) (hb : Canon.IsAnnularBand (𝓡 2) b),
          range (fun t : ℝ => b (t, 0)) = x.range →
            bandClass M.orientation hb 1 ∈ modelGroup hΦ K := by
  obtain ⟨τ, hτ, hτK⟩ := h
  obtain ⟨e, he, -, hcore, -⟩ := exists_twistClass_of_isDehnTwist Φ hΦ hτ
  refine ⟨he.parallel 0, hcore, fun x hx b hb hr => ?_⟩
  refine Transitivity.twistClass_mem_of_positive (modelGroup hΦ K)
    (p := Canon.Skein.Torus.planeOrientation) (C := x.range) (fun b hb hp hr => ?_) hb hr
  obtain ⟨θ, hθ⟩ := exists_isDehnTwist_of_twistClass Φ hΦ hb hp
  obtain ⟨b', hb', hp', hr', hθ'⟩ := exists_twistClass_of_isDehnTwist Φ hΦ hθ
  rw [modelGroup, Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← hθ'.trans (DehnLickorish.twistClass_eq_of_range_core hb' hb hp' hp
      (hr'.trans (image_preimage_eq _ Φ.surjective)) 1), MulEquiv.symm_apply_apply]
  have h : CurveClass.mk x.range x.isSimpleClosedCurve_range =
      CurveClass.mk (he.parallel 0).range (he.parallel 0).isSimpleClosedCurve_range := hx
  have h' := congrArg (CurveClass.map Φ.toHomeomorph.symm) h
  rw [CurveClass.map_mk, CurveClass.map_mk, CurveClass.mk_eq_mk_iff,
    Homeomorph.image_symm] at h'
  have he' : Φ.toHomeomorph ⁻¹' (he.parallel 0).range = s := by
    rw [show (he.parallel 0).range = Φ '' s from hcore]
    exact preimage_image_eq _ Φ.injective
  rw [he'] at h'
  have heq := hθ.isLeftDehnTwist.eq_of_isotopic hτ.isLeftDehnTwist (hr ▸ h')
  rw [map_inv, map_inv, inv_inj] at heq
  exact heq ▸ hτK

/-- The transverse system of a side on the model. -/
theorem exists_model_side {γ A B : Set S} {a : ℕ} {c : ℕ → Set S} {y : Set S}
    (h : IsSideSystem Sg K γ A a c y) (ha : 1 ≤ a) (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcov : A ∪ B = γᶜ) {x : Canon.SimpleClosedCurve (𝓡 2) M.carrier}
    (hx : x.range = Φ '' γ) :
    ∃ (d : ℕ → Canon.SimpleClosedCurve (𝓡 2) M.carrier)
      (z : Canon.SimpleClosedCurve (𝓡 2) M.carrier),
      (∀ i ∈ humphriesIndices a, (d i).range ⊆ Φ '' A) ∧ z.range ⊆ Φ '' A ∧
      (∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, humphriesMeets i j →
        (d i).IsTransverse (d j) ∧ ((d i).range ∩ (d j).range).ncard = 1) ∧
      (∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, i ≠ j → ¬ humphriesMeets i j →
        Disjoint (d i).range (d j).range) ∧
      z.IsTransverse (d 2) ∧ (z.range ∩ (d 2).range).ncard = 1 ∧
      (∀ i, 1 ≤ i → i ≤ 2 * a → i ≠ 2 → Disjoint z.range (d i).range) ∧
      (2 ≤ a → ∀ W : Set M.carrier, IsPreconnected W → (W ∩ x.range).Nonempty →
        (W ∩ (d 3).range).Nonempty → (W ∩ ((d 1).range ∪ z.range)).Nonempty) ∧
      (∀ i ∈ humphriesIndices a, ∀ (b : ℝ × ℝ → M.carrier) (hb : Canon.IsAnnularBand (𝓡 2) b),
        range (fun t : ℝ => b (t, 0)) = (d i).range →
          bandClass M.orientation hb 1 ∈ modelGroup hΦ K) ∧
      ∀ (b : ℝ × ℝ → M.carrier) (hb : Canon.IsAnnularBand (𝓡 2) b),
        range (fun t : ℝ => b (t, 0)) = z.range →
          bandClass M.orientation hb 1 ∈ modelGroup hΦ K := by
  classical
  obtain ⟨y₀, hy₀, hy₀K⟩ := exists_curve_model hΦ h.twist_extra
  have hex : ∀ i, ∃ e : Canon.SimpleClosedCurve (𝓡 2) M.carrier, i ∈ humphriesIndices a →
      e.range = Φ '' c i ∧ ∀ x : Canon.SimpleClosedCurve (𝓡 2) M.carrier,
        x.curveClass = e.curveClass → ∀ (b : ℝ × ℝ → M.carrier)
          (hb : Canon.IsAnnularBand (𝓡 2) b), range (fun t : ℝ => b (t, 0)) = x.range →
            bandClass M.orientation hb 1 ∈ modelGroup hΦ K := fun i => by
    by_cases hi : i ∈ humphriesIndices a
    · exact (exists_curve_model hΦ (h.twist i hi)).imp fun e he _ => he
    · exact ⟨y₀, fun h => absurd h hi⟩
  choose c₀ hc₀ using hex
  have hidx : ∀ i, 1 ≤ i → i ≤ 2 * a → i ∈ humphriesIndices a := fun i h1 h2 => by
    unfold humphriesIndices; split <;> simp <;> omega
  have h1 := hidx 1 le_rfl (by omega)
  have h2 := hidx 2 (by omega) (by omega)
  have hopen : ∀ {U : Set S}, IsOpen U → IsOpen (Φ '' U) := fun hU =>
    Φ.toHomeomorph.isOpenMap _ hU
  obtain ⟨d, z, hd, hz, hdA, hzA, hmeets, hdisj, hzt, hz1, hzd, hsep⟩ := exists_transverse_side
    (γ := x) (hopen hA) (hopen hB) (disjoint_image_of_injective Φ.injective hAB)
    (by rw [← image_union, hcov, hx, image_compl_eq (f := Φ) Φ.bijective]) ha c₀ y₀
    (fun i hi => (hc₀ i hi).1 ▸ image_mono (h.subset i hi))
    (hy₀ ▸ image_mono h.subset_extra)
    (fun i hi j hj hij => by
      rw [(hc₀ i hi).1, (hc₀ j hj).1]
      exact (h.crossOnce i hi j hj hij).image Φ.toHomeomorph.isOpenEmbedding)
    (fun i hi j hj hne hij => by
      rw [(hc₀ i hi).1, (hc₀ j hj).1]
      exact disjoint_image_of_injective Φ.injective (h.disjoint i hi j hj hne hij))
    (by
      rw [(hc₀ 2 h2).1, hy₀]
      exact h.crossOnce_extra.image Φ.toHomeomorph.isOpenEmbedding)
    (fun i hi hne => by
      rw [(hc₀ i hi).1, hy₀]
      exact disjoint_image_of_injective Φ.injective (h.disjoint_extra i hi hne))
    fun h2a W hW hWx i hi hi1 hi2 hWi => by
      have hback : ∀ s : Set S, (W ∩ Φ '' s).Nonempty → (Φ ⁻¹' W ∩ s).Nonempty :=
        fun s ⟨_, hw, t, ht, e⟩ => ⟨t, show Φ t ∈ W from e ▸ hw, ht⟩
      obtain ⟨t, ht, htu⟩ := h.separates h2a _
        (hW.preimage_of_isOpenMap Φ.injective Φ.toHomeomorph.isOpenMap
          (Φ.surjective.range_eq ▸ subset_univ W))
        (hback γ (hx ▸ hWx)) i hi hi1 hi2 (hback _ ((hc₀ i hi).1 ▸ hWi))
      refine ⟨Φ t, ht, ?_⟩
      rw [(hc₀ 1 h1).1, hy₀, ← image_union]
      exact mem_image_of_mem Φ htu
  exact ⟨d, z, hdA, hzA, hmeets, hdisj, hzt, hz1, hzd, hsep,
    fun i hi => (hc₀ i hi).2 _ (hd i), hy₀K _ hz⟩

/-- The curves of a transverse system below a component form a chain on it. -/
theorem exists_chain_side {x : Canon.SimpleClosedCurve (𝓡 2) M.carrier} {C : x.CutAndCap}
    {p : C.surface.carrier} {a : ℕ} (ha : 1 ≤ a)
    {d : ℕ → Canon.SimpleClosedCurve (𝓡 2) M.carrier}
    (hd : ∀ i ∈ humphriesIndices a, (d i).range ⊆ sideSet C p)
    (hmeets : ∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, humphriesMeets i j →
      (d i).IsTransverse (d j) ∧ ((d i).range ∩ (d j).range).ncard = 1)
    (hdisj : ∀ i ∈ humphriesIndices a, ∀ j ∈ humphriesIndices a, i ≠ j → ¬ humphriesMeets i j →
      Disjoint (d i).range (d j).range) :
    ∃ e : ℕ → Canon.SimpleClosedCurve (𝓡 2) (side C p).carrier,
      Canon.IsTransverseChain e (2 * a) := by
  classical
  have hidx : ∀ i, 1 ≤ i → i ≤ 2 * a → i ∈ humphriesIndices a := fun i h1 h2 => by
    unfold humphriesIndices; split <;> simp <;> omega
  have hex : ∀ i, ∃ e : Canon.SimpleClosedCurve (𝓡 2) (side C p).carrier,
      i ∈ humphriesIndices a → ∀ t, incl C p (e t) = C.toFun (d i t) := fun i => by
    by_cases hi : i ∈ humphriesIndices a
    · exact (exists_curve_side _ (hd i hi)).imp fun _ h _ => h
    · exact ⟨(exists_curve_side _ (hd 1 (hidx 1 le_rfl (by omega)))).choose,
        fun h => absurd h hi⟩
  choose e he using hex
  refine ⟨e, fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 => ?_⟩ <;>
    have hi := hidx i h1 (by omega)
  · have hj := hidx (i + 1) (by omega) h2
    exact isTransverse_side (hmeets i hi _ hj (.inl ⟨h1, rfl⟩)).1 (hd i hi) (hd _ hj) (he i hi)
      (he _ hj)
  · have hj := hidx (i + 1) (by omega) h2
    rw [ncard_inter_side (hd i hi) (hd _ hj) (he i hi) (he _ hj)]
    exact (hmeets i hi _ hj (.inl ⟨h1, rfl⟩)).2
  · have hj := hidx j (by omega) h3
    exact disjoint_side (hdisj i hi j hj (by omega) (by unfold humphriesMeets; omega)) (hd i hi)
      (hd j hj) (he i hi) (he j hj)

/-- **The stabiliser.** A subgroup with the twist about a separating curve, those of a system on
each side and, if the sides have one genus, one class fixing that of the
curve no representative of which keeps both sides holds every class fixing that of the curve. -/
theorem mem_of_smul_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = g)
    {γ A B : Set S} (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hcov : A ∪ B = γᶜ)
    (hγK : ∃ τ, IsDehnTwist Sg.orientation ∅ γ τ ∧ toHomeoMod Sg.orientation τ ∈ K)
    {c d : ℕ → Set S} {y z : Set S} (hc : IsSideSystem Sg K γ A a c y)
    (hd : IsSideSystem Sg K γ B b d z)
    (hγ : IsSimpleClosedCurve γ)
    (hswap : a = b → ∃ u ∈ K, u • CurveClass.mk γ hγ = CurveClass.mk γ hγ ∧
      ∀ h : diffeoGroup Sg.orientation (∅ : Set S),
        toHomeoMod Sg.orientation (QuotientGroup.mk h) = u → (h : S ≃ₜ S) '' γ = γ →
          ((h : S ≃ₜ S) '' A ∩ B).Nonempty)
    {k : HomeoMod Sg.orientation (∅ : Set S)}
    (hk : k • CurveClass.mk γ hγ = CurveClass.mk γ hγ) : k ∈ K := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨M, Φ, hΦ, hM⟩ := Sg.exists_model_other
  have := hM.connectedSpace
  obtain ⟨x, hx, hxK⟩ := exists_curve_model hΦ hγK
  obtain ⟨C⟩ := x.nonempty_cutAndCap
  -- the complement
  have hcovM : Φ '' A ∪ Φ '' B = x.rangeᶜ := by
    rw [← image_union, hcov, hx, image_compl_eq (f := Φ) Φ.bijective]
  have hAM : IsOpen (Φ '' A) := Φ.toHomeomorph.isOpenMap _ hA
  have hBM : IsOpen (Φ '' B) := Φ.toHomeomorph.isOpenMap _ hB
  have hABM := disjoint_image_of_injective Φ.injective hAB
  have hne : ∀ {A : Set S} {a c y}, IsSideSystem Sg K γ A a c y → (Φ '' A).Nonempty :=
    fun {A a c y} h => by
      obtain ⟨φ, -, hφ, -⟩ := h.crossOnce_extra
      exact ⟨_, mem_image_of_mem Φ (h.subset_extra (hφ.symm ▸ mem_singleton _ :
        φ (0, 0) ∈ y ∩ c 2).1)⟩
  have hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0) := by
    refine disc₂_notMem_connectedComponent fun hconn => ?_
    rw [← hcovM] at hconn
    obtain ⟨w, hw⟩ := hne hd
    exact Set.disjoint_left.1 hABM (hconn.isPreconnected.subset_left_of_subset_union hAM hBM hABM
      subset_rfl (by
        obtain ⟨v, hv⟩ := hne hc
        exact ⟨v, .inl hv, hv⟩) (.inr hw)) hw
  have hp₁ : ∀ z ∈ C.centres, z ∈ connectedComponent (C.disc₁ 0) → z = C.disc₁ 0 := by
    rintro z (rfl | rfl) hz
    exacts [rfl, absurd hz hsep]
  have hp₂ : ∀ z ∈ C.centres, z ∈ connectedComponent (C.disc₂ 0) → z = C.disc₂ 0 := by
    rintro z (rfl | rfl) hz
    · exact absurd ((connectedComponent_eq hz).symm ▸ mem_connectedComponent) hsep
    · rfl
  -- the statement, with the sides in order
  suffices key : ∀ {A B : Set S} {a b : ℕ} {c d : ℕ → Set S} {y z : Set S}, IsOpen A → IsOpen B →
      Disjoint A B → A ∪ B = γᶜ → 1 ≤ a → 1 ≤ b → a + b = g → IsSideSystem Sg K γ A a c y →
      IsSideSystem Sg K γ B b d z → (a = b → ∃ u ∈ K,
        u • CurveClass.mk γ hγ = CurveClass.mk γ hγ ∧
        ∀ h : diffeoGroup Sg.orientation (∅ : Set S),
          toHomeoMod Sg.orientation (QuotientGroup.mk h) = u → (h : S ≃ₜ S) '' γ = γ →
            ((h : S ≃ₜ S) '' A ∩ B).Nonempty) →
      sideSet C (C.disc₁ 0) ⊆ Φ '' A → sideSet C (C.disc₂ 0) ⊆ Φ '' B → k ∈ K by
    have hsplit : ∀ {P : Set M.carrier}, IsConnected P → P ⊆ x.rangeᶜ →
        P ⊆ Φ '' A ∨ P ⊆ Φ '' B := fun {P} hP hPs => by
      by_cases h : (P ∩ Φ '' A).Nonempty
      · exact .inl (hP.isPreconnected.subset_left_of_subset_union hAM hBM hABM (hcovM ▸ hPs) h)
      · exact .inr fun w hw => (hcovM.symm ▸ hPs hw : w ∈ Φ '' A ∪ Φ '' B).resolve_left
          fun hA => h ⟨w, hw, hA⟩
    have hboth : ∀ {Q : Set M.carrier} {R : Set M.carrier}, R.Nonempty → Disjoint Q R →
        Q ∪ R = x.rangeᶜ → ¬ (sideSet C (C.disc₁ 0) ⊆ Q ∧ sideSet C (C.disc₂ 0) ⊆ Q) :=
      fun {Q R} ⟨w, hw⟩ hQR hQRc hQ => by
        rcases (sideSet_union (C := C)).symm ▸ (hQRc ▸ .inr hw : w ∈ x.rangeᶜ) with h | h
        exacts [Set.disjoint_left.1 hQR (hQ.1 h) hw, Set.disjoint_left.1 hQR (hQ.2 h) hw]
    rcases hsplit (isConnected_sideSet (.inl rfl) hp₁) inter_subset_left with h₁ | h₁ <;>
      rcases hsplit (isConnected_sideSet (.inr rfl) hp₂) inter_subset_left with h₂ | h₂
    · exact absurd ⟨h₁, h₂⟩ (hboth (hne hd) hABM hcovM)
    · exact key hA hB hAB hcov ha hb hab hc hd hswap h₁ h₂
    · refine key hB hA hAB.symm ((union_comm _ _).trans hcov) hb ha (by omega) hd hc
        (fun h => ?_) h₁ h₂
      obtain ⟨u, hu, huγ, hu'⟩ := hswap h.symm
      refine ⟨u⁻¹, inv_mem hu, inv_smul_eq_iff.2 huγ.symm, fun f hf hfγ => ?_⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, htB⟩ := hu' f⁻¹ (by rw [QuotientGroup.mk_inv, map_inv, hf, inv_inv])
        (by
          conv_lhs => rw [← hfγ]
          exact (f : S ≃ₜ S).toEquiv.symm_image_image γ)
      exact ⟨t, ⟨_, htB, (f : S ≃ₜ S).apply_symm_apply t⟩, ht⟩
    · exact absurd ⟨h₁, h₂⟩ (hboth (hne hc) hABM.symm ((union_comm _ _).trans hcovM))
  intro A B a b c d y z hA hB hAB hcov ha hb hab hc hd hswap h₁ h₂
  have hcovM : Φ '' A ∪ Φ '' B = x.rangeᶜ := by
    rw [← image_union, hcov, hx, image_compl_eq (f := Φ) Φ.bijective]
  have hABM := disjoint_image_of_injective Φ.injective hAB
  have hs₁ : Φ '' A ⊆ sideSet C (C.disc₁ 0) := fun w hw =>
    ((sideSet_union (C := C)).symm ▸ (hcovM ▸ .inl hw : w ∈ x.rangeᶜ)).resolve_right
      fun h => Set.disjoint_left.1 hABM hw (h₂ h)
  have hs₂ : Φ '' B ⊆ sideSet C (C.disc₂ 0) := fun w hw =>
    ((sideSet_union (C := C)).symm ▸ (hcovM ▸ .inr hw : w ∈ x.rangeᶜ)).resolve_left
      fun h => Set.disjoint_left.1 hABM (h₁ h) hw
  obtain ⟨d₁, z₁, hd₁, hz₁, hm₁, hdj₁, ht₁, hn₁, hzd₁, hW₁, hK₁, hzK₁⟩ :=
    exists_model_side hΦ hc ha hA hB hAB hcov hx
  obtain ⟨d₂, z₂, hd₂, hz₂, hm₂, hdj₂, ht₂, hn₂, hzd₂, hW₂, hK₂, hzK₂⟩ :=
    exists_model_side hΦ hd hb hB hA hAB.symm ((union_comm _ _).trans hcov) hx
  obtain ⟨e₁, he₁⟩ := exists_chain_side ha (fun i hi => (hd₁ i hi).trans hs₁) hm₁ hdj₁
  obtain ⟨e₂, he₂⟩ := exists_chain_side hb (fun i hi => (hd₂ i hi).trans hs₂) hm₂ hdj₂
  obtain ⟨hT₁, hT₂⟩ := isSurfaceOfType_side hM hsep hab.symm he₁ he₂
  obtain ⟨D₁⟩ := nonempty_sideTwists ha hT₁ (.inl rfl) hp₁ (fun i hi => (hd₁ i hi).trans hs₁)
    hm₁ hdj₁ (hz₁.trans hs₁) ht₁ hn₁ hzd₁ hK₁ hzK₁ hW₁
  obtain ⟨D₂⟩ := nonempty_sideTwists hb hT₂ (.inr rfl) hp₂ (fun i hi => (hd₂ i hi).trans hs₂)
    hm₂ hdj₂ (hz₂.trans hs₂) ht₂ hn₂ hzd₂ hK₂ hzK₂ hW₂
  have hgenus : D₁.genus = D₂.genus → a = b := fun h => by
    obtain ⟨φ₁, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType _ hT₁
    obtain ⟨φ₂, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType _ hT₂
    have e₁ := D₁.homTwoCard_side.symm.trans ((Canon.homTwoCard_congr φ₁.toHomeomorph).trans
      (Canon.StandardSurface.homTwoCard_surface a))
    have e₂ := D₂.homTwoCard_side.symm.trans ((Canon.homTwoCard_congr φ₂.toHomeomorph).trans
      (Canon.StandardSurface.homTwoCard_surface b))
    have := Nat.pow_right_injective le_rfl e₁
    have := Nat.pow_right_injective le_rfl e₂
    omega
  -- diffeomorphisms of the surface and of the model
  have hmk : ∀ u : diffeoGroup Sg.orientation (∅ : Set S),
      modEquivOtherOfDiffeomorph Φ hΦ (QuotientGroup.mk u) =
        Canon.MappingClassGroup.mk M.orientation ∅
          (diffeoGroupEquivOther (Manifold.Orientation.ofOther M.orientation) ∅
            (diffeoGroupCongr Φ hΦ u)) := fun u => by
    show modEquivOther _ (modCongr Φ hΦ (QuotientGroup.mk u)) = _
    rw [modCongr_mk, modEquivOther_mk]
    rfl
  -- a class fixing that of the curve is that of a map carrying it to one homotopic to it
  have hrep : ∀ k : HomeoMod Sg.orientation (∅ : Set S),
      k • CurveClass.mk γ hγ = CurveClass.mk γ hγ →
        ∃ f, toHomeoMod Sg.orientation ((modEquivOtherOfDiffeomorph Φ hΦ).symm
            (Canon.MappingClassGroup.mk M.orientation ∅ f)) = k ∧
          ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
            LoopHomotopic (fun t => (f : M.carrier ≃ₜ M.carrier) (x t)) fun t => x (ε * t) := by
    intro k hk
    obtain ⟨m, rfl⟩ := ((Sg.bijective_toHomeoMod (by omega)).2.comp
      (modEquivOtherOfDiffeomorph Φ hΦ).symm.surjective) k
    obtain ⟨f, rfl⟩ := Canon.MappingClassGroup.mk_surjective M.orientation ∅ m
    refine ⟨f, rfl, ?_⟩
    have hclass : (x.mapDiffeomorph (Transitivity.toDiffeomorph f)).curveClass = x.curveClass := by
      set F : diffeoGroup Sg.orientation (∅ : Set S) := (diffeoGroupCongr Φ hΦ).symm
        ((diffeoGroupEquivOther (Manifold.Orientation.ofOther M.orientation) ∅).symm f) with hF
      have hFk : modEquivOtherOfDiffeomorph Φ hΦ (QuotientGroup.mk F) =
          Canon.MappingClassGroup.mk M.orientation ∅ f := by
        rw [hmk, hF, MulEquiv.apply_symm_apply]
        exact congrArg (Canon.MappingClassGroup.mk M.orientation ∅)
          ((diffeoGroupEquivOther (Manifold.Orientation.ofOther M.orientation) ∅).apply_symm_apply
            f)
      have h := congrArg (CurveClass.map Φ.toHomeomorph) hk
      simp only [comp_apply] at h
      rw [← hFk, MulEquiv.symm_apply_apply, toHomeoMod_mk, CurveClass.mk_smul,
        ← CurveClass.map_trans, CurveClass.map_mk, CurveClass.map_mk] at h
      refine Eq.trans ?_ (h.trans ?_)
      · refine CurveClass.mk_eq_mk_iff.2 ?_
        rw [x.range_mapDiffeomorph, hx, image_image]
        refine (congrArg (IsotopicWithCompactSupport _) (image_congr fun w _ => ?_)).mpr (.refl _)
        show Φ (Φ.symm ((f : M.carrier ≃ₜ M.carrier) (Φ w))) = (f : M.carrier ≃ₜ M.carrier) (Φ w)
        exact Φ.apply_symm_apply _
      · exact CurveClass.mk_eq_mk_iff.2 (hx ▸ .refl _)
    exact Canon.SimpleClosedCurve.exists_loopHomotopic_of_curveClass_eq hclass
  obtain ⟨f, rfl, ε, hε, hloop⟩ := hrep k hk
  refine mk_mem_of_loopHomotopic (H := modelGroup hΦ K) (by omega) hM hsep
    (fun e he hr => hxK x rfl e he hr) D₁ D₂ (fun h => ?_) hε hloop
  obtain ⟨u, hu, huγ, huA⟩ := hswap (hgenus h)
  obtain ⟨r₀, rfl, δ, hδ, hloop₀⟩ := hrep u huγ
  obtain ⟨r, hr, hrx⟩ := exists_mk_eq_image_eq hsep D₁ D₂ hδ hloop₀
  set v : diffeoGroup Sg.orientation (∅ : Set S) := (diffeoGroupCongr Φ hΦ).symm
    ((diffeoGroupEquivOther (Manifold.Orientation.ofOther M.orientation) ∅).symm r) with hv
  have hvr : modEquivOtherOfDiffeomorph Φ hΦ (QuotientGroup.mk v) =
      Canon.MappingClassGroup.mk M.orientation ∅ r := by
    rw [hmk, hv, MulEquiv.apply_symm_apply]
    exact congrArg (Canon.MappingClassGroup.mk M.orientation ∅)
      ((diffeoGroupEquivOther (Manifold.Orientation.ofOther M.orientation) ∅).apply_symm_apply r)
  have hvx : (v : S ≃ₜ S) '' γ = γ := Φ.injective.image_injective <| by
    show Φ '' ((v : S ≃ₜ S) '' γ) = Φ '' γ
    rw [← hx, ← hrx, hx, image_image, image_image]
    refine image_congr fun w _ => ?_
    show Φ (Φ.symm ((r : M.carrier ≃ₜ M.carrier) (Φ w))) = _
    rw [Φ.apply_symm_apply]
  obtain ⟨_, ⟨t, ht, rfl⟩, htB⟩ :=
    huA v (by rw [← hr, ← hvr, MulEquiv.symm_apply_apply]) hvx
  -- the side is connected, so goes onto the other
  have hr₁ : (r : M.carrier ≃ₜ M.carrier) '' sideSet C (C.disc₁ 0) ⊆ Φ '' B := by
    refine ((isConnected_sideSet (.inl rfl) hp₁).isPreconnected.image _
      (map_continuous _).continuousOn).subset_right_of_subset_union (Φ.toHomeomorph.isOpenMap _ hA)
      (Φ.toHomeomorph.isOpenMap _ hB) hABM ?_ ?_
    · show _ ⊆ Φ '' A ∪ Φ '' B
      rw [hcovM]
      refine (image_mono inter_subset_left).trans ?_
      rw [image_compl_eq (f := (r : M.carrier ≃ₜ M.carrier)) (Homeomorph.bijective _), hrx]
    · refine ⟨_, mem_image_of_mem _ (hs₁ (mem_image_of_mem Φ ht)), _, htB, ?_⟩
      show Φ (Φ.symm ((r : M.carrier ≃ₜ M.carrier) (Φ t))) = _
      rw [Φ.apply_symm_apply]
  obtain ⟨w, hw, hrw⟩ := exists_strictAnti_of_exchange (r := r) hsep
    hrx fun y hy => hs₂ (hr₁ (mem_image_of_mem _ hy))
  exact ⟨r, w, by rw [modelGroup, Subgroup.mem_comap, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, hr]; exact hu, hw, hrw⟩

end BordismPresentation.Separating
