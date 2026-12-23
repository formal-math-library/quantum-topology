import Canon.Lemmas.Bordism.Torus.HandleConstant
import Canon.Lemmas.Bordism.Torus.ProductComap
import Canon.Lemmas.Bordism.Torus.ProductPullback
import Canon.Lemmas.Bordism.Torus.StructuredFamily

/-!
# Homotopies of pulled back structures

A path of maps and of continuous families of linear maps, injective on the tangent spaces, gives a
path of pulled back structures, so the cells of the two ends lie in one path component.

## Main results

* `HigherBord.StructuredSubset.piZero_mk_cell_eq_of_pullbacks`: this invariance.
* `HigherBord.StructuredSubset.piZero_mk_cell_comap_eq`: the case of one map.
* `HigherBord.StructuredSubset.piZero_mk_cell_comap_chart`: cells of a pulled back structure over
  an open set on which the linear maps are joined to those of a chart.
-/

noncomputable section

open Bundle Set Function HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.StructuredSubset

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n a b : ℕ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ V] in
/-- Fitting cuts depend on the manifold only. -/
theorem Fits.congr_carrier {N N' : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ}
    {I : Cuts a b} (h : N.Fits f I) (hc : N'.carrier = N.carrier) : N'.Fits f I := by
  cases N
  cases N'
  subst hc
  exact h

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The total space points of a structure pulled back. -/
theorem total_comap (N : StructuredSubset F E n V') {M : Set V} (hM : IsSubmanifold n M)
    {g : V → V'} (hgM : ∀ v ∈ M, g v ∈ N.carrier) {L : V → V →L[ℝ] V'}
    (hmem : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L v u ∈ tangentSpace N.carrier (g v))
    (hinj : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L v u = 0 → u = 0) (hg : ContinuousOn g M)
    (hL : ContinuousOn L M) {v u : V} (hv : v ∈ (N.comap hM hgM hmem hinj hg hL).carrier)
    (hu : u ∈ tangentSpace (N.comap hM hgM hmem hinj hg hL).carrier v) {v' u' : V'}
    (hv' : v' ∈ N.carrier) (hu' : u' ∈ tangentSpace N.carrier v') (ev : g v = v')
    (eu : L v u = u') :
    (N.comap hM hgM hmem hinj hg hL).total ⟨v, hv⟩ ⟨u, hu⟩ = N.total ⟨v', hv'⟩ ⟨u', hu'⟩ := by
  subst ev eu
  rfl

/-- **Homotopic pullbacks have cells in one path component**: two structures on one manifold are
the ends of a path of pullbacks of a third structure, along a path of maps and of families of
linear maps. -/
theorem piZero_mk_cell_eq_of_pullbacks (N : StructuredSubset F E n V')
    (N₀ N₁ : StructuredSubset F E n V) (hc : N₁.carrier = N₀.carrier) {g : ℝ → V → V'}
    (hg : Continuous fun z : N₀.carrier × Icc (0 : ℝ) 1 => g z.2 z.1)
    (hgN : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ N₀.carrier, g p v ∈ N.carrier) {L : ℝ → V → V →L[ℝ] V'}
    (hL : Continuous fun z : N₀.carrier × Icc (0 : ℝ) 1 => L z.2 z.1)
    (hmem : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ N₀.carrier, ∀ u ∈ tangentSpace N₀.carrier v,
      L p v u ∈ tangentSpace N.carrier (g p v))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ N₀.carrier, ∀ u ∈ tangentSpace N₀.carrier v,
      L p v u = 0 → u = 0)
    (h₀ : ∀ (v u : V) (hv : v ∈ N₀.carrier) (hu : u ∈ tangentSpace N₀.carrier v)
      (hv' : g 0 v ∈ N.carrier) (hu' : L 0 v u ∈ tangentSpace N.carrier (g 0 v)),
      N₀.total ⟨v, hv⟩ ⟨u, hu⟩ = N.total ⟨_, hv'⟩ ⟨_, hu'⟩)
    (h₁ : ∀ (v u : V) (hv : v ∈ N₁.carrier) (hu : u ∈ tangentSpace N₁.carrier v)
      (hv' : g 1 v ∈ N.carrier) (hu' : L 1 v u ∈ tangentSpace N.carrier (g 1 v)),
      N₁.total ⟨v, hv⟩ ⟨u, hu⟩ = N.total ⟨_, hv'⟩ ⟨_, hu'⟩)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (hI₀ : N₀.Fits f I)
    (hI₁ : N₁.Fits f I) :
    SSet.π₀.mk (N₀.cell f hf I hI₀) = SSet.π₀.mk (N₁.cell f hf I hI₁) := by
  let S : StructuredFamily F E n V :=
    { carrier := N₀.carrier
      isSubmanifold := N₀.isSubmanifold
      base := fun z => N.base ⟨g z.2 z.1, hgN z.2 z.2.2 z.1 z.1.2⟩
      continuous_base := N.continuous_base.comp (hg.subtype_mk _)
      triv := fun z => (N.comapTangentEquiv N₀.isSubmanifold (g := g z.2) (hgN z.2 z.2.2)
        (L := L z.2) (hmem z.2 z.2.2) (hinj z.2 z.2.2) z.1).trans
          (N.triv ⟨g z.2 z.1, hgN z.2 z.2.2 z.1 z.1.2⟩)
      continuous_triv := by
        let φ : {w : V × V // w.1 ∈ N₀.carrier ∧ w.2 ∈ tangentSpace N₀.carrier w.1} ×
            Icc (0 : ℝ) 1 →
            {w : V' × V' // w.1 ∈ N.carrier ∧ w.2 ∈ tangentSpace N.carrier w.1} :=
          fun q => ⟨(g q.2 q.1.1.1, L q.2 q.1.1.1 q.1.1.2), hgN _ q.2.2 _ q.1.2.1,
            hmem _ q.2.2 _ q.1.2.1 _ q.1.2.2⟩
        have hc : Continuous fun q : {w : V × V // w.1 ∈ N₀.carrier ∧
            w.2 ∈ tangentSpace N₀.carrier w.1} × Icc (0 : ℝ) 1 =>
              ((⟨q.1.1.1, q.1.2.1⟩ : N₀.carrier), q.2) :=
          (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).subtype_mk
            _).prodMk continuous_snd
        have hφ : Continuous φ := Continuous.subtype_mk
          ((hg.comp hc).prodMk ((hL.comp hc).clm_apply
            ((continuous_snd.comp continuous_subtype_val).comp continuous_fst))) _
        exact N.continuous_triv.comp hφ }
  have hS : ∀ p, (S.at' p).Fits f I := fun p => hI₀
  have h := S.piZero_mk_cell_at_eq_of_homotopy (f := fun z : V × ℝ => f z.1)
    (hf.comp contDiff_fst) (hS 0).toHomotopy
  refine (N₀.piZero_mk_cell_eq_of_total_eq (S.at' 0) rfl ?_ hf hI₀ (hS 0)).trans
    (h.trans ((S.at' 1).piZero_mk_cell_eq_of_total_eq N₁ hc ?_ hf (hS 1) hI₁))
  · exact fun v u hv hu _ _ => (h₀ v u hv hu (hgN 0 ⟨le_rfl, zero_le_one⟩ v hv)
      (hmem 0 ⟨le_rfl, zero_le_one⟩ v hv u hu)).symm
  · intro v u hv hu hv' hu'
    exact h₁ v u hv' hu' (hgN 1 ⟨zero_le_one, le_rfl⟩ v hv)
      (hmem 1 ⟨zero_le_one, le_rfl⟩ v hv u hu)

/-- **Homotopic families of linear maps pull back to structures with cells in one path
component.** -/
theorem piZero_mk_cell_comap_eq (N : StructuredSubset F E n V') {M : Set V}
    (hM : IsSubmanifold n M) {g : V → V'} (hgM : ∀ v ∈ M, g v ∈ N.carrier)
    (hg : ContinuousOn g M) {L : ℝ → V → V →L[ℝ] V'}
    (hL : Continuous fun z : M × Icc (0 : ℝ) 1 => L z.2 z.1)
    (hmem : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ M, ∀ u ∈ tangentSpace M v,
      L p v u ∈ tangentSpace N.carrier (g v))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L p v u = 0 → u = 0)
    {L₀ L₁ : V → V →L[ℝ] V'} (hL₀ : ∀ v ∈ M, L 0 v = L₀ v) (hL₁ : ∀ v ∈ M, L 1 v = L₁ v)
    (hm₀ : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L₀ v u ∈ tangentSpace N.carrier (g v))
    (hi₀ : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L₀ v u = 0 → u = 0) (hc₀ : ContinuousOn L₀ M)
    (hm₁ : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L₁ v u ∈ tangentSpace N.carrier (g v))
    (hi₁ : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L₁ v u = 0 → u = 0) (hc₁ : ContinuousOn L₁ M)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a b}
    (h₀ : (N.comap hM hgM hm₀ hi₀ hg hc₀).Fits f I)
    (h₁ : (N.comap hM hgM hm₁ hi₁ hg hc₁).Fits f I) :
    SSet.π₀.mk ((N.comap hM hgM hm₀ hi₀ hg hc₀).cell f hf I h₀) =
      SSet.π₀.mk ((N.comap hM hgM hm₁ hi₁ hg hc₁).cell f hf I h₁) :=
  N.piZero_mk_cell_eq_of_pullbacks (N.comap hM hgM hm₀ hi₀ hg hc₀) (N.comap hM hgM hm₁ hi₁ hg hc₁)
    rfl (g := fun _ => g) (hg.domRestrict.comp continuous_fst) (fun _ _ => hgM) hL hmem hinj
    (fun v u hv hu hv' hu' => N.total_comap hM hgM hm₀ hi₀ hg hc₀ hv hu hv' hu' rfl
      (DFunLike.congr_fun (hL₀ v hv).symm u))
    (fun v u hv hu hv' hu' => N.total_comap hM hgM hm₁ hi₁ hg hc₁ hv hu hv' hu' rfl
      (DFunLike.congr_fun (hL₁ v hv).symm u)) hf h₀ h₁

/-- **A pulled back structure over a chart**: over an open set `O` of `M` the linear maps are
joined to maps that the derivative of a chart `φ : M ∩ O → N'.carrier ∩ O'` carries to the
structure of `N'`; then cells with their boxes there correspond up to paths. -/
theorem piZero_mk_cell_comap_chart (N : StructuredSubset F E n V') {M : Set V}
    (hM : IsSubmanifold n M) {g : V → V'} (hgM : ∀ v ∈ M, g v ∈ N.carrier)
    {L₀ : V → V →L[ℝ] V'}
    (hm₀ : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L₀ v u ∈ tangentSpace N.carrier (g v))
    (hi₀ : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L₀ v u = 0 → u = 0) (hg : ContinuousOn g M)
    (hc₀ : ContinuousOn L₀ M) {O : Set V} (hO : IsOpen O) {L : ℝ → V → V →L[ℝ] V'}
    (hL : Continuous fun z : (M ∩ O : Set V) × Icc (0 : ℝ) 1 => L z.2 z.1)
    (hL₀ : ∀ v ∈ M ∩ O, L 0 v = L₀ v)
    (hmem : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ M ∩ O, ∀ u ∈ tangentSpace M v,
      L p v u ∈ tangentSpace N.carrier (g v))
    (hinj : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ M ∩ O, ∀ u ∈ tangentSpace M v, L p v u = 0 → u = 0)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (N' : StructuredSubset F E n W) {O' : Set W} (hO' : IsOpen O') {φ : V → W} {k : W → V}
    (hφ : ContDiff ℝ ∞ φ) (hk : ContDiff ℝ ∞ k) (hφM : MapsTo φ (M ∩ O) (N'.carrier ∩ O'))
    (hkM : MapsTo k (N'.carrier ∩ O') (M ∩ O)) (hkφ : LeftInvOn k φ (M ∩ O))
    (hφk : LeftInvOn φ k (N'.carrier ∩ O'))
    (hstr : ∀ (v u : V) (h : g v ∈ N.carrier) (hu : L 1 v u ∈ tangentSpace N.carrier (g v))
      (h' : φ v ∈ N'.carrier) (hu' : fderiv ℝ φ v u ∈ tangentSpace N'.carrier (φ v)),
      v ∈ M ∩ O → u ∈ tangentSpace M v → N'.total ⟨_, h'⟩ ⟨_, hu'⟩ = N.total ⟨_, h⟩ ⟨_, hu⟩)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {f' : W → Fin (1 + 1) → ℝ}
    (hf' : ContDiff ℝ ∞ f') (hff' : EqOn (f' ∘ φ) f (M ∩ O)) {I : Cuts a b}
    (h : (N.comap hM hgM hm₀ hi₀ hg hc₀).Fits f I) (h' : N'.Fits f' I)
    {K : Set V} (hK : IsClosed K) (hKO : K ⊆ O) (hbox : ∀ v ∈ M, I.InBox (f v) → v ∈ K)
    {K' : Set W} (hK' : IsClosed K') (hKO' : K' ⊆ O')
    (hbox' : ∀ z ∈ N'.carrier, I.InBox (f' z) → z ∈ K') :
    SSet.π₀.mk ((N.comap hM hgM hm₀ hi₀ hg hc₀).cell f hf I h) =
      SSet.π₀.mk (N'.cell f' hf' I h') := by
  have hR := h.restrict hO hK hKO hbox
  have hR' := h'.restrict hO' hK' hKO' hbox'
  rw [← cell_restrict _ hf hO h hR fun v hv hb => hKO (hbox v hv hb),
    ← N'.cell_restrict hf' hO' h' hR' fun z hz hb => hKO' (hbox' z hz hb)]
  have hMO : IsSubmanifold n (M ∩ O) := isSubmanifold_inter_open hM hO
  have hT : ∀ v ∈ M ∩ O, ∀ u ∈ tangentSpace (M ∩ O) v, u ∈ tangentSpace M v :=
    fun v hv u hu => (tangentSpace_inter_of_isOpen hO hv.2 : tangentSpace (M ∩ O) v = _) ▸ hu
  have hgP : ∀ v ∈ M ∩ O, g v ∈ N.carrier := fun v hv => hgM v hv.1
  have hm : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ M ∩ O, ∀ u ∈ tangentSpace (M ∩ O) v,
      L p v u ∈ tangentSpace N.carrier (g v) := fun p hp v hv u hu =>
    hmem p hp v hv u (hT v hv u hu)
  have hi : ∀ p ∈ Icc (0 : ℝ) 1, ∀ v ∈ M ∩ O, ∀ u ∈ tangentSpace (M ∩ O) v,
      L p v u = 0 → u = 0 := fun p hp v hv u hu => hinj p hp v hv u (hT v hv u hu)
  have hcL : ∀ p : Icc (0 : ℝ) 1, ContinuousOn (L p) (M ∩ O) := fun p =>
    continuousOn_iff_continuous_domRestrict.2 (hL.comp (continuous_id.prodMk continuous_const))
  let S : Icc (0 : ℝ) 1 → StructuredSubset F E n V := fun p =>
    N.comap hMO hgP (hm p.1 p.2) (hi p.1 p.2) (hg.mono inter_subset_left) (hcL p)
  have hS : ∀ p, (S p).Fits f I := fun p => hR.congr_carrier rfl
  have e₀ : SSet.π₀.mk (((N.comap hM hgM hm₀ hi₀ hg hc₀).restrict O hO).cell f hf I hR) =
      SSet.π₀.mk ((S 0).cell f hf I (hS 0)) := by
    refine piZero_mk_cell_eq_of_transport ((N.comap hM hgM hm₀ hi₀ hg hc₀).restrict O hO) (S 0)
      (g := id) (h := id) contDiff_id contDiff_id (mapsTo_id _) (mapsTo_id _) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun v u u' hu => ?_) hf hf (fun _ _ => rfl) hR
    refine Eq.trans ?_ ((N.comap hM hgM hm₀ hi₀ hg hc₀).total_restrict hO
      (u' := ⟨(u : V), hT v v.2 u u.2⟩) rfl).symm
    exact N.total_congr (v := ⟨g v, hgP v v.2⟩) rfl
      (show L 0 v u' = L₀ (v : V) u by rw [hL₀ v v.2]; simpa using congrArg (L₀ (v : V)) hu)
  have e₁ : SSet.π₀.mk ((S 1).cell f hf I (hS 1)) =
      SSet.π₀.mk ((N'.restrict O' hO').cell f' hf' I hR') := by
    refine piZero_mk_cell_eq_of_transport (S 1) (N'.restrict O' hO') hφ hk hφM hkM hkφ hφk
      (fun v u u' hu => ?_) hf hf' hff' (hS 1)
    have hu'' : fderiv ℝ φ v u ∈ tangentSpace N'.carrier (φ v) := hu ▸
      (tangentSpace_inter_of_isOpen hO' (hφM v.2).2 :
        tangentSpace (N'.carrier ∩ O') (φ v) = _) ▸ u'.2
    refine (total_restrict_mk N' hO' (hφM v.2) (hφM v.2).1 u' hu'' hu).trans ?_
    exact hstr v u (hgP v v.2) (hm 1 (1 : Icc (0 : ℝ) 1).2 v v.2 u u.2) (hφM v.2).1 hu'' v.2
      (hT v v.2 u u.2)
  exact e₀.trans ((N.piZero_mk_cell_comap_eq hMO hgP (hg.mono inter_subset_left) (L := L) hL hm hi
    (fun _ _ => rfl) (fun _ _ => rfl) (hm 0 (0 : Icc (0 : ℝ) 1).2) (hi 0 (0 : Icc (0 : ℝ) 1).2)
    (hcL 0) (hm 1 (1 : Icc (0 : ℝ) 1).2) (hi 1 (1 : Icc (0 : ℝ) 1).2) (hcL 1) hf (hS 0)
    (hS 1)).trans e₁)

end HigherBord.StructuredSubset
