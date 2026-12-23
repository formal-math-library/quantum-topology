/-
A basis of the space of a connected surface in which connected fillings are integral.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PathBasis
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPairPairing
import Canon.Bridge.Proofs.GilmerMasbaum.SurgeryScalar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Union

/-!
# A basis of the space of a connected surface over a subring

Let `a` be a primitive `2 p`-th root of unity, `p = 2 m + 1`, and `R` a subring of `ℂ` with `a`,
its inverse and the inverses of the `a ^ d - a ^ (-d)`, `p ∤ d`.  The complement of a standard
handlebody, with the combinations over `R` of links that the probes of the path basis name, gives
a basis of the space of a connected surface.  It lies in the span over `R` of connected fillings,
every connected filling has, up to one factor `η ^ N κ ^ s`, coordinates in `R`, and the
coordinates are combinations over `R` of the values against connected tests, divided by `η κ ^ k`.

## Main results

* `Canon.bhmvSpace.exists_basis_integral`.
-/

noncomputable section

open Set Function Module
open Canon.Skein.SpaceBracket (spaceBracket)
open scoped Manifold ContDiff

namespace Canon

variable {a : ℂˣ} {R : Subring ℂ}

/-- The bracket of a link in space lies in every subring with the parameter and its inverse. -/
theorem Skein.SpaceBracket.spaceBracket_mk_mem (hA : (a : ℂ) ∈ R) (hA' : ((a⁻¹ : ℂˣ) : ℂ) ∈ R)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    spaceBracket a (SkeinModule.mk (standardOrientation 3) ℂ a L) ∈ R := by
  let B : Rˣ := ⟨⟨a, hA⟩, ⟨_, hA'⟩, Subtype.ext a.mul_inv, Subtype.ext a.inv_mul⟩
  have hB : Units.map (R.subtype : R →* ℂ) B = a := Units.ext rfl
  rw [spaceBracket_mk, ← hB, linkValue_map B R.subtype]
  exact SetLike.coe_mem _

namespace StandardPair

variable {g : ℕ} {S : ExtendedSurface}
  {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)
  {p₀ : standardHandlebodyUnion [g]} (hp₀ : p₀ ∉ range c)

/-- A far link with the framed points of an outer link has the same pairing in space with the
links of the handlebody side as that outer link has with their vectors. -/
theorem spaceBracket_unionMap_farLink (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : Disjoint K.image (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3))))
    (L : FramedLink (collarModel 2) (complement hc hp₀).carrier) (hL hL0)
    (hLK : (farLink hc hp₀ L hL hL0).support = K.support)
    (M : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space) :
    spaceBracket a (SkeinModule.unionMap ℂ a (contMDiff_subtype_val.comp (contMDiff_nearMap hc))
        (Subtype.val_injective.comp (injective_nearMap hc))
        (isOrientationPreserving_val_nearMap (p₀ := p₀) hc)
        (farLink hc hp₀ L hL hL0) (disjoint_farLink_nearMap hc hp₀ L)
        (SkeinModule.mk (I := collarModel 2) (reverseDomain (p₀ := p₀) hc).orientation ℂ a M)) =
      spaceBracket a (BHMVPlanar.outerPairing ℂ a K hK (bhmvStateSpace.vector ℂ a (M.map
        (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap hc).injective_mfderiv))) := by
  rw [SkeinModule.unionMap_mk, BHMVPlanar.outerPairing_vector,
    Skein.joinClass_eq ℂ a (hK.mono_right (BHMVPlanar.image_inSpace_subset _)).symm,
    SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)]
  rw [FramedLink.support_union, FramedLink.support_union, hLK]
  congr 1
  refine (FramedLink.support_map ..).trans (Eq.trans ?_ (FramedLink.support_map ..).symm)
  rw [FramedLink.support_map, image_image_tangentMap
    (fun v _ => (contMDiff_nearMap hc).mdifferentiable (by simp) _)
    (fun v _ => contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)]

end StandardPair

open StandardPair in
/-- **A basis over a subring.** -/
theorem bhmvSpace.exists_basis_integral {m : ℕ} (hm : 1 ≤ m)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1))) (hA : (a : ℂ) ∈ R)
    (hA' : ((a⁻¹ : ℂˣ) : ℂ) ∈ R)
    (hR : ∀ d : ℕ, ¬ 2 * m + 1 ∣ d → ((a : ℂ) ^ d - ((a⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ R)
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    (S : ExtendedSurface) [ConnectedSpace S.surface.carrier] :
    ∃ (n : ℕ) (b : Basis (Fin n) ℂ (bhmvSpace θ S)),
      (∀ i, b i ∈ Submodule.span R {u | ∃ x : LinkedBordism ExtendedSurface.empty S,
        ConnectedSpace x.bordism.carrier ∧ u = vector θ x}) ∧
      (∀ x : LinkedBordism ExtendedSurface.empty S, ConnectedSpace x.bordism.carrier →
        ∃ (N : ℕ) (s : ℤ), ∀ i, ∃ r ∈ R, b.repr (vector θ x) i =
          LinkDiagram.so3Eta (2 * m + 1) a ^ N * LinkDiagram.bhmvKappa (2 * m + 1) a ^ s * r) ∧
      ∃ k : ℤ, ∀ i, ∃ F ∈ Submodule.span R {f : bhmvSpace θ S →ₗ[ℂ] ℂ |
          ∃ y : LinkedBordism S ExtendedSurface.empty,
            ConnectedSpace y.bordism.carrier ∧ f = evaluate θ y},
        ∀ v, b.repr v i = (LinkDiagram.so3Eta (2 * m + 1) a *
          LinkDiagram.bhmvKappa (2 * m + 1) a ^ k)⁻¹ * F v := by
  classical
  have hp : 3 ≤ 2 * m + 1 := by omega
  have : Nonempty S.surface.carrier := inferInstance
  have : Nonempty S.surface.reverse.carrier := ‹Nonempty S.surface.carrier›
  have : ConnectedSpace S.surface.reverse.carrier := ‹ConnectedSpace S.surface.carrier›
  obtain ⟨g, e, he⟩ := StandardSurface.exists_diffeomorph_standardSurface S.surface.reverse
  have hc := (StandardCollar.isBoundaryCollar g).comp_diffeomorph e he
  obtain ⟨p₀, hp₀⟩ := exists_notMem_range hc
  obtain ⟨v, φ, u, hv, hφ, hdiag, hu⟩ := BHMVPlanar.exists_pathBasis (g := g) hm ha hA hA' hR
  obtain ⟨hfin, hle⟩ := BHMVPlanar.finrank_bhmvStateSpace_le_card_colouredPath (g := g) hm ha
  have hvspan : Submodule.span ℂ (range v) = ⊤ := by
    have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.2 fun w hw x => by
      have := congrArg (φ x) hw
      simpa [map_sum, hdiag, (hu x).1] using this
    exact hli.span_eq_top_of_card_eq_finrank' (le_antisymm hli.fintype_card_le_finrank hle)
  obtain ⟨k, hk⟩ := exists_evaluate_eq_bracket hc hp₀ hp ha hθ
  set C := LinkDiagram.so3Eta (2 * m + 1) a * LinkDiagram.bhmvKappa (2 * m + 1) a ^ k
  have hC : C ≠ 0 := mul_ne_zero (LinkDiagram.eta_ne_zero ha hp)
    (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp))
  let Test := {K : FramedLink (collarModel 2) (handlebodies (p₀ := p₀) hc).carrier //
    ∀ i t, (K.band i t).proj ∈ (collarModel 2).interior (handlebodies (p₀ := p₀) hc).carrier}
  let state : (Test →₀ ℂ) →ₗ[ℂ] bhmvStateSpace ℂ a [g] :=
    Finsupp.linearCombination ℂ fun K => bhmvStateSpace.vector ℂ a
      ((K.1 : FramedLink (collarModel 2) (reverseDomain (p₀ := p₀) hc).Space).map
        (contMDiff_nearMap hc) (injective_nearMap hc)
        (isOrientationPreserving_nearMap hc).injective_mfderiv)
  let τ : Test → bhmvSpace θ S →ₗ[ℂ] ℂ := fun K =>
    evaluate θ ((testPair (p₀ := p₀) hc 0).withLink K.1 K.2)
  let T : (Test →₀ ℂ) →ₗ[ℂ] (bhmvSpace θ S →ₗ[ℂ] ℂ) := Finsupp.linearCombination ℂ τ
  -- classes in the span over the subring come with tests
  have hlift : ∀ z ∈ Submodule.span R (range (bhmvStateSpace.vector ℂ a (genera := [g]))),
      ∃ x, state x = z ∧ T x ∈ Submodule.span R (range τ) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨L, rfl⟩ := hz
      obtain ⟨K, hK, hKL⟩ := exists_vector_map_nearMap_eq hc (A := a) p₀ L
      refine ⟨Finsupp.single ⟨K, hK⟩ 1, ?_, ?_⟩
      · simp only [state, Finsupp.linearCombination_single, one_smul]
        exact hKL
      · simp only [T, Finsupp.linearCombination_single, one_smul]
        exact Submodule.subset_span ⟨_, rfl⟩
    | zero => exact ⟨0, map_zero _, by rw [map_zero]; exact zero_mem _⟩
    | add z z' _ _ hz hz' =>
      obtain ⟨x, hx, hxT⟩ := hz
      obtain ⟨x', hx', hxT'⟩ := hz'
      exact ⟨x + x', by rw [map_add, hx, hx'], by rw [map_add]; exact add_mem hxT hxT'⟩
    | smul r z _ hz =>
      obtain ⟨x, hx, hxT⟩ := hz
      exact ⟨(r : ℂ) • x, by rw [map_smul, hx]; rfl,
        by rw [map_smul]; exact Submodule.smul_mem _ r hxT⟩
  choose x hx hxT using fun j => hlift _ (hv j)
  -- probes come with fillings
  let G : Set (bhmvSpace θ S) := {u | ∃ z : LinkedBordism ExtendedSurface.empty S,
    ConnectedSpace z.bordism.carrier ∧ u = vector θ z}
  have hcon : ConnectedSpace (fillingPair hc hp₀ 0).bordism.carrier :=
    connectedSpace_complement hc hp₀
  have hfill : ∀ ψ ∈ Submodule.span R (BHMVPlanar.bracketPairings a [g]),
      ∃ w ∈ Submodule.span R G, ∀ y, T y w = C * ψ (state y) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨K, hK, rfl⟩ := hψ
      obtain ⟨L, hL, hL0, hLK⟩ := exists_farLink_support_eq hc hp₀ K hK
      refine ⟨vector θ ((fillingPair hc hp₀ 0).withLink L hL),
        Submodule.subset_span ⟨_, hcon, rfl⟩, fun y => ?_⟩
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy', mul_add]
      | single M r =>
        simp only [T, state, Finsupp.linearCombination_single, LinearMap.smul_apply, map_smul,
          smul_eq_mul, LinearMap.comp_apply, τ]
        refine ((congrArg (r * ·) (hk L hL hL0 M.1 M.2)).trans
          (congrArg (r * ·) (congrArg (C * ·)
            (spaceBracket_unionMap_farLink hc hp₀ K hK L hL hL0 hLK M.1)))).trans ?_
        exact mul_left_comm r C _
    | zero => exact ⟨0, zero_mem _, fun y => by simp⟩
    | add ψ ψ' _ _ h h' =>
      obtain ⟨w, hw, e⟩ := h
      obtain ⟨w', hw', e'⟩ := h'
      exact ⟨w + w', add_mem hw hw', fun y => by
        rw [map_add, e, e', LinearMap.add_apply, mul_add]⟩
    | smul r ψ _ h =>
      obtain ⟨w, hw, e⟩ := h
      exact ⟨r • w, Submodule.smul_mem _ r hw, fun y => by
        rw [Subring.smul_def, map_smul, e, LinearMap.smul_apply, Subring.smul_def, smul_eq_mul,
          smul_eq_mul]
        ring⟩
  choose w hwG hw using fun j => hfill _ (hφ j)
  have hdual : ∀ i j, T (x i) (w j) = if i = j then C * u j else 0 := fun i j => by
    rw [hw, hx, hdiag]
    split_ifs <;> simp
  -- the tests of the handlebody side lie in the span of the dual family
  have hsep : ∀ v' : bhmvSpace θ S, (∀ i, T (x i) v' = 0) → v' = 0 := fun v' hv' => by
    refine eq_zero_of_forall_evaluate_eq_zero hc hp₀ hp ha hθ fun K hK => ?_
    have hmem : state (Finsupp.single ⟨K, hK⟩ 1) ∈ Submodule.span ℂ (range v) :=
      hvspan ▸ Submodule.mem_top
    obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
    have h0 : T (Finsupp.single ⟨K, hK⟩ 1 - ∑ i, l i • x i) = 0 :=
      linearCombination_evaluate_eq_zero hc hp₀ hp ha hθ _ (by
        show state _ = 0
        simp only [map_sub, map_sum, map_smul, hx, hl, sub_self])
    have := LinearMap.congr_fun h0 v'
    simpa [T, τ, map_sub, map_sum, hv', sub_eq_zero] using this
  have hli : LinearIndependent ℂ w := Fintype.linearIndependent_iff.2 fun l hl i => by
    have := congrArg (T (x i)) hl
    simpa [map_sum, hdual, hC, (hu i).1] using this
  have hspan : ⊤ ≤ Submodule.span ℂ (range w) := fun v' _ => by
    have h : v' - ∑ j, (T (x j) v' / (C * u j)) • w j = 0 := hsep _ fun i => by
      simp [map_sub, map_sum, hdual, hC, (hu i).1]
    rw [sub_eq_zero.1 h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set b := Basis.mk hli hspan
  have hb : ∀ j, b j = w j := Basis.mk_apply hli hspan
  have hrepr : ∀ v' i, b.repr v' i = (C * u i)⁻¹ * T (x i) v' := fun v' i => by
    conv_rhs => rw [← b.sum_repr v']
    simp only [map_sum, map_smul, hb, hdual, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    field_simp [(hu i).1]
  refine ⟨_, b.reindex (Fintype.equivFin _), fun i => ?_, fun z hz => ?_, k, fun i => ?_⟩
  · rw [Basis.reindex_apply, hb]
    exact hwG _
  · obtain ⟨N, s, z', hz', e'⟩ := exists_smul_span_of_connected (R := R) hp ha hθ
      (fun _ => Skein.coeff_levelKirbyColour_mem hA hA' _ _) (fillingPair hc hp₀ 0)
      (⟨0, Or.inl rfl⟩ : ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
        (zero_notMem_range hc hp₀)).carrier) z
    refine ⟨N, s, fun i => ?_⟩
    suffices h : ∀ f ∈ Submodule.span R (range τ), ∃ r ∈ R, f z' = C * r by
      obtain ⟨r, hr, er⟩ := h _ (hxT ((Fintype.equivFin _).symm i))
      refine ⟨(u ((Fintype.equivFin _).symm i))⁻¹ * r, mul_mem (hu _).2.2 hr, ?_⟩
      rw [Basis.repr_reindex_apply, e', map_smul, Finsupp.smul_apply, hrepr, er, smul_eq_mul]
      field_simp
    intro f hf
    clear e'
    induction hz' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, hL, hL0, rfl⟩ := hy
      have hL0' : ∀ i t, ((reverseDomain hc).outside (zero_mem_carrier hc hp₀)
          (zero_notMem_range hc hp₀)).val (L.band i t).proj ≠ 0 := fun i t h =>
        hL0 i t (Subtype.ext h)
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨M, rfl⟩ := hf
        refine ⟨_, ?_, hk L hL hL0' M.1 M.2⟩
        have key : ∀ {X L'}, X = SkeinModule.mk (standardOrientation 3) ℂ a L' →
            spaceBracket a X ∈ R := fun h =>
          h ▸ Skein.SpaceBracket.spaceBracket_mk_mem hA hA' _
        exact key (SkeinModule.unionMap_mk ..)
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add f f' _ _ h h' =>
        obtain ⟨r, hr, e⟩ := h
        obtain ⟨r', hr', e'⟩ := h'
        exact ⟨r + r', add_mem hr hr', by rw [LinearMap.add_apply, e, e', mul_add]⟩
      | smul c f _ h =>
        obtain ⟨r, hr, e⟩ := h
        exact ⟨c * r, mul_mem c.2 hr, by
          rw [LinearMap.smul_apply, e, Subring.smul_def, smul_eq_mul]; ring⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y y' _ _ h h' =>
      obtain ⟨r, hr, e⟩ := h
      obtain ⟨r', hr', e'⟩ := h'
      exact ⟨r + r', add_mem hr hr', by rw [map_add, e, e', mul_add]⟩
    | smul c y _ h =>
      obtain ⟨r, hr, e⟩ := h
      exact ⟨c * r, mul_mem c.2 hr, by
        rw [Subring.smul_def, map_smul, e, smul_eq_mul]; ring⟩
  · set j := (Fintype.equivFin _).symm i
    refine ⟨(⟨(u j)⁻¹, (hu j).2.2⟩ : R) • T (x j),
      Submodule.smul_mem _ _ (Submodule.span_mono ?_ (hxT j)), fun v' => ?_⟩
    · rintro _ ⟨M, rfl⟩
      exact ⟨_, connectedSpace_handlebodies hc hp₀, rfl⟩
    · rw [Basis.repr_reindex_apply, hrepr, LinearMap.smul_apply, Subring.smul_def, smul_eq_mul,
        mul_inv, mul_assoc]

end Canon

end
