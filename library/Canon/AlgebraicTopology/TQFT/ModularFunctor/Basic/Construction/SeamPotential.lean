import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.Order.CompletePartialOrder

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace SeamPotential
variable {A : Type} [AddCommGroup A]

/-- a potential of ρ on a small open set around y, normalised at y -/
lemma pot (hl : LocSimple) (Y : ExtendedSurface) [LocallyPathConnectedSpace Y.carrier]
    (ρ : Coc A Y.carrier) (y : Y.carrier) (N : Set Y.carrier) (hN : N ∈ 𝓝 y) :
    ∃ (W : Set Y.carrier) (F : Y.carrier → A), IsOpen W ∧ y ∈ W ∧ W ⊆ N ∧ F y = 0 ∧
      ∀ (a b : Y.carrier) (γ : Path a b), range γ ⊆ W → ev ρ γ = F b - F a := by
  classical
  obtain ⟨U, hUo, hyU, hU⟩ := hl Y y
  have hFo : IsOpen (U ∩ interior N) := hUo.inter isOpen_interior
  have hyF : y ∈ U ∩ interior N := ⟨hyU, mem_interior_iff_mem_nhds.2 hN⟩
  have hsub : ∀ {a : Y.carrier} (h : JoinedIn (U ∩ interior N) y a), range h.somePath ⊆ U := by
    rintro a h _ ⟨t, rfl⟩
    exact (h.somePath_mem t).1
  refine ⟨pathComponentIn (U ∩ interior N) y,
    fun u => if h : JoinedIn (U ∩ interior N) y u then ev ρ h.somePath else 0,
    hFo.pathComponentIn y, mem_pathComponentIn_self hyF,
    pathComponentIn_subset.trans (inter_subset_right.trans interior_subset), ?_, ?_⟩
  · have h : JoinedIn (U ∩ interior N) y y := JoinedIn.refl hyF
    simp only [dif_pos h]
    rw [ev_homotopic ρ (hU y y _ (Path.refl y) (hsub h) ?_), ev_refl]
    rintro _ ⟨t, rfl⟩
    exact hyU
  · intro a b γ hγ
    have ha : JoinedIn (U ∩ interior N) y a := hγ ⟨0, γ.source⟩
    have hb : JoinedIn (U ∩ interior N) y b := hγ ⟨1, γ.target⟩
    have hγU : range γ ⊆ U := fun u hu => (pathComponentIn_subset (hγ hu)).1
    simp only [dif_pos ha, dif_pos hb]
    have h := hU y b hb.somePath (ha.somePath.trans γ) (hsub hb)
      (by rw [Path.trans_range]; exact union_subset (hsub ha) hγU)
    rw [ev_homotopic ρ h, ev_trans]
    abel

lemma reflect_eq_iff (s t : stdPLCircle) :
    ((t : Fin (2 + 1) →₀ ℝ) = Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ)) ↔
      t = stdPLCircle.reflect s := by
  rw [Subtype.ext_iff]
  show _ ↔ _ = stdPLCircle.reflectLinear s
  rw [stdPLCircle.reflectLinear_apply]

lemma rel_iff (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (u u' : Y.carrier) :
    Y.GluingRel τ u u' ↔ ∃ i, (τ i ≠ i ∧ τ (τ i) = i) ∧ ∃ s,
      u = Y.param i s ∧ u' = Y.param (τ i) (stdPLCircle.reflect s) := by
  constructor
  · rintro ⟨i, hi, s, t, hst, rfl, rfl⟩
    exact ⟨i, hi, s, rfl, by rw [(reflect_eq_iff s t).1 hst]⟩
  · rintro ⟨i, hi, s, rfl, rfl⟩
    exact ⟨i, hi, s, _, (reflect_eq_iff s _).2 rfl, rfl, rfl⟩

lemma rel_symm (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (hτ : Function.Involutive τ)
    {u u' : Y.carrier} (h : Y.GluingRel τ u u') : Y.GluingRel τ u' u := by
  obtain ⟨i, hi, s, rfl, rfl⟩ := (rel_iff Y τ u u').1 h
  refine (rel_iff Y τ _ _).2 ⟨τ i, ⟨fun h' => hi.1 ?_, by rw [hτ (τ i)]⟩, stdPLCircle.reflect s, rfl, ?_⟩
  · rw [hτ i] at h'
    exact h'.symm
  · rw [hτ i, stdPLCircle.reflect_reflect]

lemma q_eq (hf : Fibre) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : ExtendedSurface} {e : Z.carrier ≃ₜ Y.GluedSpace τ} (he : Y.IsGluingVia τ Z e)
    (u u' : Y.carrier) : qmap Y τ Z e u = qmap Y τ Z e u' ↔ u = u' ∨ Y.GluingRel τ u u' := by
  rw [← hf Y τ he.1 u u']
  exact e.symm.injective.eq_iff

/-- a saturated potential around one point of a fibre gives the conclusion of SeamPot -/
lemma finish (hf : Fibre) {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : ExtendedSurface} {e : Z.carrier ≃ₜ Y.GluedSpace τ} (he : Y.IsGluingVia τ Z e)
    (ρ : Coc A Y.carrier) (y : Y.carrier) (O : Set Y.carrier) (F : Y.carrier → A)
    (hO : IsOpen O) (hy : y ∈ O)
    (hsat : ∀ u u', u ∈ O → Y.GluingRel τ u u' → u' ∈ O ∧ F u = F u')
    (hpot : ∀ (a b : Y.carrier) (γ : Path a b), range γ ⊆ O → ev ρ γ = F b - F a) :
    ∃ (O : Set Y.carrier) (F : Y.carrier → A), IsOpen O ∧
      qmap Y τ Z e ⁻¹' {qmap Y τ Z e y} ⊆ O ∧
      (∀ u u', u ∈ O → qmap Y τ Z e u = qmap Y τ Z e u' → u' ∈ O ∧ F u = F u') ∧
      ∀ (a b : Y.carrier) (γ : Path a b), range γ ⊆ O → ev ρ γ = F b - F a := by
  refine ⟨O, F, hO, fun u hu => ?_, fun u u' hu h => ?_, hpot⟩
  · rcases (q_eq hf he u y).1 hu with rfl | h
    · exact hy
    · exact (hsat y u hy (rel_symm Y τ he.1 h)).1
  · rcases (q_eq hf he u u').1 h with rfl | h
    · exact ⟨hu, rfl⟩
    · exact hsat u u' hu h

lemma seams_closed (hs : SurfTop) (hc : CircTop) (Y : ExtendedSurface)
    (p : Y.boundaryIndex → Prop) : IsClosed (⋃ j, ⋃ (_ : p j), range (Y.param j)) := by
  have := (hs Y).2.1
  have := (hs Y).2.2.2.1
  have := hc.1
  refine isClosed_iUnion_of_finite fun j => ?_
  by_cases h : p j
  · simp only [h, iUnion_true]
    exact (isCompact_range ((hs Y).2.2.2.2 j)).isClosed
  · simp [h]

/-- a point off the seams -/
lemma case1 (hs : SurfTop) (hl : LocSimple) (hf : Fibre) (hc : CircTop) {Y : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} {Z : ExtendedSurface} {e : Z.carrier ≃ₜ Y.GluedSpace τ}
    (he : Y.IsGluingVia τ Z e) (ρ : Coc A Y.carrier) (y : Y.carrier)
    (hy : ¬ ∃ j, τ j ≠ j ∧ y ∈ range (Y.param j)) :
    ∃ (O : Set Y.carrier) (F : Y.carrier → A), IsOpen O ∧
      qmap Y τ Z e ⁻¹' {qmap Y τ Z e y} ⊆ O ∧
      (∀ u u', u ∈ O → qmap Y τ Z e u = qmap Y τ Z e u' → u' ∈ O ∧ F u = F u') ∧
      ∀ (a b : Y.carrier) (γ : Path a b), range γ ⊆ O → ev ρ γ = F b - F a := by
  have := (hs Y).2.2.1
  obtain ⟨W, F, hWo, hyW, -, -, hF⟩ := pot hl Y ρ y univ Filter.univ_mem
  have hS := seams_closed hs hc Y (fun j => τ j ≠ j)
  refine finish hf he ρ y (W \ ⋃ j, ⋃ (_ : τ j ≠ j), range (Y.param j)) F (hWo.sdiff hS)
    ⟨hyW, fun h => hy ?_⟩ ?_ ?_
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 h
    exact ⟨j, hj, hyj⟩
  · intro u u' hu h
    obtain ⟨i, hi, s, rfl, rfl⟩ := (rel_iff Y τ _ _).1 h
    exact (hu.2 (mem_iUnion₂.2 ⟨i, hi.1, mem_range_self s⟩)).elim
  · intro a b γ hγ
    exact hF a b γ (hγ.trans sdiff_subset)

lemma param_eq_idx (Y : ExtendedSurface) {j k : Y.boundaryIndex} {t t' : stdPLCircle}
    (h : Y.param j t = Y.param k t') : j = k := by
  by_contra hjk
  exact (Y.param_disjoint hjk).ne_of_mem (mem_range_self t) (mem_range_self t') h

/-- a point on a seam -/
lemma case2 (hs : SurfTop) (hl : LocSimple) (hf : Fibre) (hc : CircTop) {Y : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} {Z : ExtendedSurface} {e : Z.carrier ≃ₜ Y.GluedSpace τ}
    (he : Y.IsGluingVia τ Z e) (ρ : Coc A Y.carrier) (hm : Matched Y τ ρ) (i : Y.boundaryIndex)
    (hi : τ i ≠ i) (s : stdPLCircle) :
    ∃ (O : Set Y.carrier) (F : Y.carrier → A), IsOpen O ∧
      qmap Y τ Z e ⁻¹' {qmap Y τ Z e (Y.param i s)} ⊆ O ∧
      (∀ u u', u ∈ O → qmap Y τ Z e u = qmap Y τ Z e u' → u' ∈ O ∧ F u = F u') ∧
      ∀ (a b : Y.carrier) (γ : Path a b), range γ ⊆ O → ev ρ γ = F b - F a := by
  classical
  have := (hs Y).2.1
  have := (hs Y).2.2.1
  have hcont := (hs Y).2.2.2.2
  have := hc.1
  have := hc.2.2.2
  have hτ := he.1
  have hxx : Y.param i s ≠ Y.param (τ i) (stdPLCircle.reflect s) :=
    fun h => hi (param_eq_idx Y h).symm
  obtain ⟨N, N', hNo, hN'o, hxN, hxN', hNN'⟩ := t2_separation hxx
  obtain ⟨W, F, hWo, hxW, hWN, hFx, hF⟩ := pot hl Y ρ _ N (hNo.mem_nhds hxN)
  obtain ⟨W', F', hW'o, hxW', hW'N, hF'x, hF'⟩ := pot hl Y ρ _ N' (hN'o.mem_nhds hxN')
  have hWW : Disjoint W W' := hNN'.mono hWN hW'N
  have hGo : IsOpen {t | Y.param i t ∈ W ∧ Y.param (τ i) (stdPLCircle.reflect t) ∈ W'} :=
    (hWo.preimage (hcont i)).inter (hW'o.preimage ((hcont (τ i)).comp continuous_reflect))
  obtain ⟨G, hGo, hsG, hG⟩ : ∃ G : Set stdPLCircle, IsOpen G ∧ s ∈ G ∧ ∀ t ∈ G,
      Y.param i t ∈ W ∧ Y.param (τ i) (stdPLCircle.reflect t) ∈ W' :=
    ⟨_, hGo, ⟨hxW, hxW'⟩, fun t ht => ht⟩
  obtain ⟨J, hJo, hsJ, hJ⟩ : ∃ J : Set stdPLCircle, IsOpen J ∧ s ∈ J ∧ ∀ t ∈ J, JoinedIn G s t :=
    ⟨pathComponentIn G s, hGo.pathComponentIn s, mem_pathComponentIn_self hsG, fun t ht => ht⟩
  have hJG : ∀ t ∈ J, Y.param i t ∈ W ∧ Y.param (τ i) (stdPLCircle.reflect t) ∈ W' :=
    fun t ht => hG t (hJ t ht).mem.2
  have key : ∀ t ∈ J, F (Y.param i t) = F' (Y.param (τ i) (stdPLCircle.reflect t)) := by
    intro t ht
    have ht' := hJ t ht
    have h1 := hF _ _ (ht'.somePath.map (paramC Y i).continuous) (by
      rintro _ ⟨r, rfl⟩
      show paramC Y i _ ∈ W
      rw [paramC_apply hs]
      exact (hG _ (ht'.somePath_mem r)).1)
    have h2 := hF' _ _ ((ht'.somePath.map reflC.continuous).map (paramC Y (τ i)).continuous) (by
      rintro _ ⟨r, rfl⟩
      show paramC Y (τ i) (reflC _) ∈ W'
      rw [paramC_apply hs]
      exact (hG _ (ht'.somePath_mem r)).2)
    have h3 : ev (pull (paramC Y i) ρ) ht'.somePath =
        ev (pull reflC (pull (paramC Y (τ i)) ρ)) ht'.somePath := by rw [hm i hi]
    rw [ev_pull, ev_pull, ev_pull, h1, h2] at h3
    simp only [paramC_apply hs, reflC, ContinuousMap.coe_mk, hFx, hF'x, sub_zero] at h3
    exact h3
  set K := (⋃ j, ⋃ (_ : τ j ≠ j ∧ j ≠ i ∧ j ≠ τ i), range (Y.param j)) ∪ Y.param i '' Jᶜ ∪
    Y.param (τ i) '' (stdPLCircle.reflect ⁻¹' J)ᶜ with hKdef
  have hK : IsClosed K := ((seams_closed hs hc Y _).union
    (hJo.isClosed_compl.isCompact.image (hcont i)).isClosed).union
    ((hJo.preimage continuous_reflect).isClosed_compl.isCompact.image (hcont (τ i))).isClosed
  have mem1 : ∀ t ∈ J, Y.param i t ∉ K := by
    rintro t ht ((h | ⟨t', ht', heq⟩) | ⟨t', ht', heq⟩)
    · obtain ⟨j, ⟨-, hji, -⟩, t', heq⟩ := mem_iUnion₂.1 h
      exact hji (param_eq_idx Y heq)
    · exact ht' ((Y.param_injective i heq) ▸ ht)
    · exact hi (param_eq_idx Y heq)
  have mem2 : ∀ t ∈ J, Y.param (τ i) (stdPLCircle.reflect t) ∉ K := by
    rintro t ht ((h | ⟨t', ht', heq⟩) | ⟨t', ht', heq⟩)
    · obtain ⟨j, ⟨-, -, hji⟩, t', heq⟩ := mem_iUnion₂.1 h
      exact hji (param_eq_idx Y heq)
    · exact hi (param_eq_idx Y heq).symm
    · exact ht' (show stdPLCircle.reflect t' ∈ J by rw [Y.param_injective _ heq]; simpa using ht)
  have onseam : ∀ j t, τ j ≠ j → Y.param j t ∉ K → j = i ∨ j = τ i := by
    intro j t hj h
    by_contra hji
    exact h (Or.inl (Or.inl (mem_iUnion₂.2 ⟨j, ⟨hj, not_or.1 hji⟩, mem_range_self t⟩)))
  have inJ1 : ∀ t, Y.param i t ∉ K → t ∈ J := fun t h => by
    by_contra ht
    exact h (Or.inl (Or.inr ⟨t, ht, rfl⟩))
  have inJ2 : ∀ t, Y.param (τ i) t ∉ K → stdPLCircle.reflect t ∈ J := fun t h => by
    by_contra ht
    exact h (Or.inr ⟨t, ht, rfl⟩)
  have hnW : ∀ u ∈ W', u ∉ W := fun u hu hu' => hWW.ne_of_mem hu' hu rfl
  refine finish hf he ρ (Y.param i s) ((W ∪ W') \ K) (fun u => if u ∈ W then F u else F' u)
    ((hWo.union hW'o).sdiff hK) ⟨Or.inl hxW, mem1 s hsJ⟩ ?_ ?_
  · intro u u' hu h
    obtain ⟨j, hj, t, rfl, rfl⟩ := (rel_iff Y τ _ _).1 h
    rcases onseam j t hj.1 hu.2 with rfl | rfl
    · have ht := inJ1 t hu.2
      refine ⟨⟨Or.inr (hJG t ht).2, mem2 t ht⟩, ?_⟩
      simp only [if_pos (hJG t ht).1, if_neg (hnW _ (hJG t ht).2)]
      exact key t ht
    · have ht := inJ2 t hu.2
      have e1 : Y.param (τ (τ i)) (stdPLCircle.reflect t) = Y.param i (stdPLCircle.reflect t) := by
        rw [hτ i]
      have e2 : Y.param (τ i) t =
          Y.param (τ i) (stdPLCircle.reflect (stdPLCircle.reflect t)) := by
        rw [stdPLCircle.reflect_reflect]
      rw [e1]
      refine ⟨⟨Or.inl (hJG _ ht).1, mem1 _ ht⟩, ?_⟩
      have hW'u : Y.param (τ i) t ∈ W' := e2 ▸ (hJG _ ht).2
      simp only [if_pos (hJG _ ht).1, if_neg (hnW _ hW'u)]
      rw [e2]
      exact (key _ ht).symm
  · intro a b γ hγ
    have hab : a ∈ range γ ∧ b ∈ range γ := ⟨⟨0, γ.source⟩, ⟨1, γ.target⟩⟩
    rcases (isConnected_range γ.continuous).isPreconnected.subset_or_subset hWo hW'o hWW
      (hγ.trans sdiff_subset) with h | h
    · simp only [if_pos (h hab.1), if_pos (h hab.2)]
      exact hF a b γ h
    · simp only [if_neg (hnW _ (h hab.1)), if_neg (hnW _ (h hab.2))]
      exact hF' a b γ h

end SeamPotential

namespace SeamPotential
/-- around every fibre of the gluing map, a saturated open set with a potential of a matched
cocycle that is constant on fibres -/
theorem seamPot (A : Type) [AddCommGroup A] (h1 : SurfTop) (h2 : LocSimple) (h3 : Fibre)
    (h4 : CircTop) : SeamPot A := by
  intro Y τ Z e he ρ hm z
  obtain ⟨y, hy⟩ := Quot.exists_rep (e z)
  have hz : z = qmap Y τ Z e y := by
    show z = e.symm (Quot.mk _ y)
    rw [hy, e.symm_apply_apply]
  subst hz
  by_cases h : ∃ j, τ j ≠ j ∧ y ∈ range (Y.param j)
  · obtain ⟨j, hj, s, rfl⟩ := h
    exact case2 h1 h2 h3 h4 he ρ hm j hj s
  · exact case1 h1 h2 h3 h4 he ρ y h

end SeamPotential

end DijkgraafWitten
