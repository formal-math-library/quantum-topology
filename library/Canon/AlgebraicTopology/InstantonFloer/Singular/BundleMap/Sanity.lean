import Canon.AlgebraicTopology.InstantonFloer.Singular.BundleMap
import Canon.Lemmas.InstantonFloer.ClutchingLoop
import Canon.Lemmas.InstantonFloer.DoubledCharts
import Canon.Lemmas.InstantonFloer.DoubledPoints
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Tests for maps of singular bundle data

Singular bundle data of a link have the standard form at the points of the link; the trivial bundle
on a doubled space does not.  Maps of bundle data can be composed, and the identity is one.  A map
of bundle data over `f` determines a map of the two double covers over `f`: this map is continuous
and keeps the sheets over a point apart.  So there is no map of bundle data that takes a point where
the space is doubled to one where it is not.
-/

namespace ComplementaryLemmas

open Set Topology MulOpposite InstantonFloer

variable {X X' X'' E E' E'' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X''] [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace E'']
  {K : Set X} {K' : Set X'} {K'' : Set X''} {p : E → K} {p' : E' → K'} {p'' : E'' → K''}

/-- **Singular bundle data of a link have the standard form at its points.** -/
theorem hasStandardForm_of_singularBundleData (P : SingularBundleData X K) {x : X} (hx : x ∈ K) :
    HasStandardForm ℝ P.bundle P.reduction x := by
  obtain ⟨φ, hφ, h0, hK, s, hs, hne, hp, τ, hτ⟩ := P.localForm x hx
  exact ⟨φ, hφ, ⟨0, h0⟩, hK, s, hs, hne, hp, τ, hτ⟩

/-- **The trivial bundle on a doubled space has the standard form nowhere.** -/
theorem not_hasStandardForm_trivial {D : Type} [TopologicalSpace D]
    (Q : Set (PrincipalBundle.trivial (NonHausdorffDouble K p) SO3).E) (x : X) :
    ¬ HasStandardForm D (PrincipalBundle.trivial (NonHausdorffDouble K p) SO3) Q x := by
  rintro ⟨φ, -, ⟨t, -⟩, -, -, -, -, -, τ, hτ, -, hequiv, -, hclutch⟩
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  let c : Bool → ℂ → NonHausdorffDouble K p × SO3 := fun b z => τ b ((t, z), 1)
  have hc (b : Bool) : Continuous fun z => (c b z).2 :=
    continuous_snd.comp ((hτ b).continuous.comp (by fun_prop))
  refine not_exists_continuous_eq_clutchingMap
    ⟨fun z => (c true z).2⁻¹ * (c false z).2, (hc true).inv.mul (hc false), fun z hz => ?_⟩
  have h1 : c false z = ((c true z).1, (c true z).2 * clutchingMap z) := by
    have h := hclutch (t, z) 1 (norm_ne_zero_iff.1 (hz ▸ one_ne_zero))
    rw [mul_one, ← one_mul (clutchingMap _), hequiv] at h
    exact h
  change (c true z).2⁻¹ * (c false z).2 = _
  rw [h1, inv_mul_cancel_left]

/-- The identity is a map of bundle data. -/
theorem isBundleDataMap_id (P : SO3Bundle (NonHausdorffDouble K p)) (Q : Set P.E) (U : Set X) :
    IsBundleDataMap P Q P Q U id id :=
  ⟨continuousOn_id, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ => Iff.rfl⟩

variable {P : SO3Bundle (NonHausdorffDouble K p)} {Q : Set P.E}
  {P' : SO3Bundle (NonHausdorffDouble K' p')} {Q' : Set P'.E}
  {P'' : SO3Bundle (NonHausdorffDouble K'' p'')} {Q'' : Set P''.E} {U : Set X} {U' : Set X'}
  {f : X → X'} {f' : X' → X''} {Φ : P.E → P'.E} {Φ' : P'.E → P''.E}

/-- Maps of bundle data can be restricted. -/
theorem IsBundleDataMap.mono {V : Set X} (h : IsBundleDataMap P Q P' Q' U f Φ) (hV : V ⊆ U) :
    IsBundleDataMap P Q P' Q' V f Φ :=
  ⟨h.1.mono fun _ hq => hV hq, fun g q hq => h.2.1 g q (hV hq), fun q hq => h.2.2.1 q (hV hq),
    fun q q' hq => h.2.2.2.1 q q' (hV hq), fun q hq => h.2.2.2.2 q (hV hq)⟩

/-- Maps of bundle data can be composed, if the first one maps `K` to `K'`. -/
theorem IsBundleDataMap.comp (h' : IsBundleDataMap P' Q' P'' Q'' U' f' Φ')
    (h : IsBundleDataMap P Q P' Q' U f Φ) (hU : MapsTo f U U') (hK : MapsTo f (U ∩ K) K') :
    IsBundleDataMap P Q P'' Q'' U (f' ∘ f) (Φ' ∘ Φ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  have hm : ∀ q, (P.proj q).proj ∈ U → (P'.proj (Φ q)).proj ∈ U' := fun q hq =>
    (h3 q hq).symm ▸ hU hq
  refine ⟨h1'.comp h1 hm, fun g q hq => ?_, fun q hq => ?_, fun q q' hq hqq' h => ?_,
    fun q hq hqK => ?_⟩
  · exact (congrArg Φ' (h2 g q hq)).trans (h2' g _ (hm q hq))
  · exact (h3' _ (hm q hq)).trans (congrArg f' (h3 q hq))
  · exact h4 q q' hq hqq' (h4' _ _ (hm q hq)
      (by rw [h3 q hq, h3 q' (hqq'.symm ▸ hq), hqq']) h)
  · exact (h5' _ (hm q hq) ((h3 q hq).symm ▸ hK ⟨hq, hqK⟩)).trans (h5 q hq hqK)

omit [TopologicalSpace X'] [TopologicalSpace E'] in
/-- A point of a bundle on a doubled space that lies over a point of the doubled subset lies over a
point of the double cover. -/
theorem exists_toSum_eq_inr {b : NonHausdorffDouble K' p'} (hb : b.proj ∈ K') :
    ∃ e, b.toSum = .inr e := by
  obtain ⟨x | e, h⟩ := b
  · exact absurd hb (h x rfl)
  · exact ⟨e, rfl⟩

/-- The double cover is a subspace of the doubled space. -/
theorem isInducing_ofCover (hp : IsOpenMap p) : IsInducing (SingularInstanton.ofCover p) := by
  refine ⟨le_antisymm (SingularInstanton.continuous_ofCover p).le_induced fun V hV => ?_⟩
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.1 (hp V hV)
  exact isOpen_induced_iff.2 ⟨_, SingularInstanton.isOpen_setOf_elim p hU hV hUV.symm, rfl⟩

/-- **A map of bundle data over `f` maps the double covers to each other.**  The map `k` of the
double covers is determined by it, is continuous and lies over `f`, and it keeps the two sheets over
a point apart. -/
theorem IsBundleDataMap.exists_sheetMap (h : IsBundleDataMap P Q P' Q' univ f Φ)
    (hf : MapsTo f K K') (hp' : IsOpenMap p') :
    ∃ k : E → E', (∀ k' : E → E', (∀ q e, (P.proj q).toSum = .inr e →
      (P'.proj (Φ q)).toSum = .inr (k' e)) ↔ k' = k) ∧ Continuous k ∧
      (∀ e, (p' (k e) : X') = f (p e)) ∧ ∀ e e', p e = p e' → k e = k e' → e = e' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have hlift (e : E) : ∃ q, P.proj q = SingularInstanton.ofCover p e := P.surjective_proj _
  choose σ hσ using hlift
  have hproj (e : E) : (P'.proj (Φ (σ e))).proj = f (p e) := by
    rw [h3 _ (mem_univ _), hσ]
    rfl
  have hk (e : E) : ∃ e', P'.proj (Φ (σ e)) = SingularInstanton.ofCover p' e' := by
    obtain ⟨e', he'⟩ := exists_toSum_eq_inr (p' := p') (b := P'.proj (Φ (σ e)))
      ((hproj e).symm ▸ hf (p e).2)
    exact ⟨e', NonHausdorffDouble.ext_toSum he'⟩
  choose k hk using hk
  have hkey (q : P.E) (e : E) (hq : P.proj q = SingularInstanton.ofCover p e) :
      P'.proj (Φ q) = SingularInstanton.ofCover p' (k e) := by
    obtain ⟨g, rfl⟩ := P.exists_smul_eq ((hσ e).trans hq.symm)
    rw [h2 _ _ (mem_univ _), P'.proj_smul, hk]
  refine ⟨k, fun k' => ⟨fun hk' => funext fun e => ?_, ?_⟩, ?_, fun e => ?_, fun e e' hp hkk => ?_⟩
  · exact Sum.inr_injective ((hk' (σ e) e (congrArg _ (hσ e))).symm.trans (congrArg _ (hk e)))
  · rintro rfl q e hq
    exact congrArg _ (hkey q e (NonHausdorffDouble.ext_toSum hq))
  · refine (isInducing_ofCover hp').continuous_iff.2 (continuous_iff_continuousAt.2 fun e => ?_)
    obtain ⟨t, ht, -⟩ := P.exists_trivialization (SingularInstanton.ofCover p e)
    have hN : ∀ᶠ e' in 𝓝 e, SingularInstanton.ofCover p e' ∈ t.baseSet :=
      (SingularInstanton.continuous_ofCover p).continuousAt (t.open_baseSet.mem_nhds ht)
    refine ContinuousAt.congr (f := fun e' => P'.proj (Φ (t.toOpenPartialHomeomorph.symm
      (SingularInstanton.ofCover p e', 1)))) ?_ ?_
    · have hΦ : Continuous Φ := continuousOn_univ.1 (h1.mono fun q _ => mem_univ _)
      refine (P'.continuous_proj.comp hΦ).continuousAt.comp (ContinuousAt.comp ?_
        ((SingularInstanton.continuous_ofCover p).prodMk continuous_const).continuousAt)
      exact t.toOpenPartialHomeomorph.continuousAt_symm (t.mem_target.2 ht)
    · filter_upwards [hN] with e' he'
      exact hkey _ e' (t.proj_symm_apply' he')
  · rw [← hproj, hk]
    rfl
  · obtain ⟨g, hg⟩ := P'.exists_smul_eq ((hk e).trans (hkk ▸ (hk e').symm))
    have hσσ := h4 (σ e') (op g • σ e) (mem_univ _)
      (by rw [P.proj_smul, hσ, hσ]; exact congrArg Subtype.val hp) ((h2 g _ (mem_univ _)).trans hg)
    have h5 : SingularInstanton.ofCover p e = SingularInstanton.ofCover p e' := by
      rw [← hσ, ← hσ, ← hσσ, P.proj_smul]
    exact Sum.inr_injective (congrArg NonHausdorffDouble.toSum h5)

/-- **No map of bundle data undoes the doubling.** -/
theorem not_isBundleDataMap_of_notMem {e e' : E} (he : e ≠ e') (hp : p e = p e')
    (hU : (p e : X) ∈ U) (hf : f (p e) ∉ K') : ¬ IsBundleDataMap P Q P' Q' U f Φ := by
  rintro ⟨-, h2, h3, h4, -⟩
  obtain ⟨q, hq⟩ := P.surjective_proj (SingularInstanton.ofCover p e)
  obtain ⟨q', hq'⟩ := P.surjective_proj (SingularInstanton.ofCover p e')
  have hqe : (P.proj q).proj = p e := congrArg NonHausdorffDouble.proj hq
  have hqe' : (P.proj q').proj = p e := by
    rw [hp]
    exact congrArg NonHausdorffDouble.proj hq'
  have hinl (b : NonHausdorffDouble K' p') (hb : b.proj = f (p e)) : b.toSum = .inl (f (p e)) := by
    obtain ⟨x | d, h⟩ := b
    · exact congrArg Sum.inl hb
    · exact absurd (hb ▸ (p' d).2) hf
  obtain ⟨g, hg⟩ := P'.exists_smul_eq (p := Φ q) (q := Φ q') (NonHausdorffDouble.ext_toSum
    ((hinl _ ((h3 q (hqe ▸ hU)).trans (congrArg f hqe))).trans
      (hinl _ ((h3 q' (hqe' ▸ hU)).trans (congrArg f hqe'))).symm))
  have h := h4 q' (op g • q) (hqe' ▸ hU) (by rw [P.proj_smul, hqe, hqe'])
    ((h2 g q (hqe ▸ hU)).trans hg)
  refine he (Sum.inr_injective (congrArg NonHausdorffDouble.toSum (?_ :
    SingularInstanton.ofCover p e = SingularInstanton.ofCover p e')))
  rw [← hq, ← hq', ← h, P.proj_smul]

end ComplementaryLemmas
