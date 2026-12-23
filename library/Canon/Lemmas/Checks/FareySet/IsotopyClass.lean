/-
An ideal triangulation on the Farey set is an isotopy class of ideal triangulations of the surface.
-/
import Canon.Lemmas.FareySet.HalfPlane
import Canon.Lemmas.Links.Surface.FareyLift
import Canon.Lemmas.QuantumTrace.Isotopy.SameLift

/-!
# The triangulations of the Farey set are the isotopy classes of the surface

An ideal triangulation of a punctured surface, lifted to the universal cover, gives a
triangulation whose vertices are the points of the Farey set.  The structure
`FareySet.IdealTriangulation` keeps of this lift only the pairs of cusps which its edges join.
This is the ideal triangulation up to isotopy, neither more nor less: every ideal triangulation
of a connected surface has such a record, every record comes from a triangulation of the surface,
and two triangulations of the surface are isotopic exactly when their records agree.

## Main results

* `Checks.FareySet.exists_equiv_isotopyClass`: the records on a Farey set are in bijection with the
  isotopy classes of ideal triangulations of the surface, with their edges indexed.
* `Checks.FareySet.exists_isGeometricLift_of_surface`: every ideal triangulation of a connected
  surface is recorded on a Farey set.
* `Checks.FareySet.exists_isGeometricLift`: every record is one of a triangulation of the surface.
* `Checks.FareySet.isIsotopic_iff_eq_reindex`: isotopic triangulations are those with the same
  record.
-/

open Filter Topology Set

namespace Checks.FareySet

open _root_.FareySet _root_.FareySet.IdealTriangulation

/-- Every ideal triangulation `mu` of a connected surface is recorded on a Farey set: it has a
universal cover with cusps, and an ideal triangulation on these cusps which is its lift. -/
theorem exists_isGeometricLift_of_surface {S : Type*} [TopologicalSpace S] [ConnectedSpace S]
    {n : ℕ} {ι : Type*} (mu : Surface.IdealTriangulation S (Fin n) ι) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E) (p : E → S)
      (cusp : C → Filter E) (T : IdealTriangulation G p cusp ι), T.IsGeometricLift mu := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, hL⟩ := exists_lift_of_surface mu
  exact ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, n, mu, π, hπ, hL, fun _ => rfl⟩

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {ι κ F F' : Type*}

/-- Every ideal triangulation on the Farey set is the lift of an ideal triangulation of the
surface. -/
theorem exists_isGeometricLift (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (mu : Surface.IdealTriangulation S (Fin n) ι), T.IsGeometricLift mu := by
  obtain ⟨n, mu, π, h1, h2, h3, h4, hL⟩ := T.exists_surface
  exact ⟨n, mu, n, mu, π, ⟨h1, h2, h3, h4⟩, hL, fun _ => rfl⟩

/-- **Two ideal triangulations of a surface are isotopic exactly when their lifts join the same
pairs of cusps.**  Let `T` and `T'` be the lifts of the ideal triangulations `mu` and `mu'` of one
surface to its universal cover, and let `α` be a permutation of the indices of the edges.  An
isotopy carries `mu` to `mu'`, the edge of index `i` to the edge of index `α i`, exactly when `T`
is `T'` with its edges re-indexed by `α`. -/
theorem isIsotopic_iff_eq_reindex {T T' : IdealTriangulation G p cusp ι}
    {mu : Surface.IdealTriangulation S F ι} {mu' : Surface.IdealTriangulation S F' ι}
    (h : T.IsGeometricLift mu) (h' : T'.IsGeometricLift mu') (α : Equiv.Perm ι) :
    mu.IsIsotopic mu' α ↔ T = T'.reindex α := by
  obtain ⟨n, mu₀, π, hπ, hL, he⟩ := h
  obtain ⟨n', mu₀', π', hπ', hL', he'⟩ := h'
  have := mu.t2Space
  have := mu.locallyCompactSpace
  have := mu.locallyConnectedSpace
  have := T.isFareyAction
  have hmap : (∀ s, T'.label s = (T.label s).map α) ↔ T = T'.reindex α := by
    refine ⟨fun h => ext_label (funext fun s => ?_), fun h s => ?_⟩
    · change T.label s = (T'.label s).map α.symm
      rw [h s, Option.map_map]
      simp
    · rw [h]
      change T'.label s = ((T'.label s).map α.symm).map α
      rw [Option.map_map]
      simp
  rw [← hmap]
  constructor
  · rintro ⟨k, hk, hedge⟩ s
    refine label_eq_map_of_isIsotopic T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
      T.tendsto_cusp (fun l hl hc ht => T.exists_le_cusp l hl ht hc) T.isLabelling T'.isLabelling
      hπ hπ' hL hL' ⟨k, hk, fun e => ?_⟩ s
    rw [he, he', hedge]
  · intro hs
    obtain ⟨-, -, k, -, -, hk, hedge, -⟩ := exists_homeomorph_faceMap_of_label_eq_map
      T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
      (fun l hl hc ht => T.exists_le_cusp l hl ht hc) T.isLabelling hπ hπ' hL hL' α hs
    exact ⟨k, hk, fun e => by rw [← he, ← he', hedge]⟩

/-- One universal cover with its cusps serves all ideal triangulations of the surface. -/
theorem exists_isGeometricLift_of_farey (T : IdealTriangulation G p cusp κ) {n : ℕ}
    (mu : Surface.IdealTriangulation S (Fin n) ι) :
    ∃ L : IdealTriangulation G p cusp ι, L.IsGeometricLift mu := by
  let Φ : S ≃ₜ {x : S // x ∉ (∅ : Set S)} :=
    (Homeomorph.Set.univ S).symm.trans (Homeomorph.setCongr (compl_empty (α := S)).symm)
  obtain ⟨L, m, mu₀, π, hπ, hL, he⟩ := Published.Links.Triangulation.exists_isGeometricLift
    (T.ofCover (p' := Φ ∘ p) Φ (.refl X) (fun _ => rfl) (fun _ _ => rfl) fun _ => map_id)
    (mu.congr Φ)
  refine ⟨L.ofCover Φ.symm (.refl X) (fun _ => (Φ.symm_apply_apply _).symm) (fun _ _ => rfl)
    fun _ => map_id, m, mu₀.congr Φ.symm, π, hπ, fun v x y h => ?_, fun e => ?_⟩
  · obtain ⟨l, hl, hlp, hrest⟩ := hL v x y h
    exact ⟨l, hl, fun z => (Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm (hlp z)), hrest⟩
  · rw [Surface.IdealTriangulation.congr_edgeSet, he, Surface.IdealTriangulation.congr_edgeSet]
    exact Φ.toEquiv.symm_image_image _

/-- A pair of cusps carries the index of an edge exactly when a lift of this edge joins them: a path
in the universal cover, over an injective run through the edge, runs at its two ends into the two
cusps. -/
theorem label_eq_some_iff_exists_lift {T : IdealTriangulation G p cusp ι}
    {mu : Surface.IdealTriangulation S F ι} (h : T.IsGeometricLift mu) (s : Sym2 C) (i : ι) :
    T.label s = some i ↔ ∃ (w : Ioo (0 : ℝ) 1 → X) (a b : C), s = s(a, b) ∧ Continuous w ∧
      Function.Injective (p ∘ w) ∧ range (p ∘ w) = mu.edgeSet i ∧
      Tendsto w (comap Subtype.val (𝓝 0)) (cusp a) ∧
      Tendsto w (comap Subtype.val (𝓝 1)) (cusp b) := by
  obtain ⟨n, mu₀, π, hπ, hL, he⟩ := h
  have := mu.t2Space
  have := mu.locallyCompactSpace
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  -- a lift of the edge
  obtain ⟨f, k, rfl⟩ := mu₀.side_surjective i
  obtain ⟨v, x, y, hc, hv⟩ := hπ.surj (f, k)
  obtain ⟨u, hu, hup, hu0, hu1⟩ := T.exists_lift_edgeArc hL hc
  rw [hv] at hup
  have hl : T.label s(v, x) = some (mu₀.side f k) := by rw [hπ.label_eq v x y hc, hv]
  have hE := isClosedEmbedding_edgeArc mu₀ f k
  constructor
  · intro hs
    obtain ⟨g, rfl⟩ := T.exists_smul_eq _ _ _ hl hs
    have e : p ∘ (fun t => g • u t) = edgeArc mu₀ f k :=
      funext fun t => (hp.map_smul _).trans (hup t)
    exact ⟨fun t => g • u t, g • v, g • x, rfl, hu.const_smul g, e ▸ hE.injective,
      by rw [e, range_edgeArc, he], T.tendsto_smul_cusp g hu0, T.tendsto_smul_cusp g hu1⟩
  · rintro ⟨w, a, b, rfl, hw, hi, hr, ha, hb⟩
    have hpw := hp.continuous.comp hw
    have hW : IsClosedEmbedding (p ∘ w) := .of_continuous_injective_isClosedMap hpw hi
      (isProperMap_iff_tendsto_cocompact.2 ⟨hpw, (tendsto_sup.2 ⟨(T.tendsto_cusp a).comp ha,
        (T.tendsto_cusp b).comp hb⟩).mono_left cocompact_Ioo_le⟩).isClosedMap
    -- the two paths run through one arc
    have hr' : range (edgeArc mu₀ f k) = range (p ∘ w) := by rw [hr, range_edgeArc, he]
    let φ : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 := hE.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr hr').trans hW.isEmbedding.toHomeomorph.symm)
    have hφ : ∀ t, p (w (φ t)) = p (u t) := fun t =>
      (congrArg Subtype.val (hW.isEmbedding.toHomeomorph.apply_symm_apply
        (Homeomorph.setCongr hr' (hE.isEmbedding.toHomeomorph t)))).trans (hup t).symm
    have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Ioo zero_lt_one)
    obtain ⟨g, hg⟩ := T.exists_smul_eq_lift (hw.comp φ.continuous) hu hφ
    have ends : ∀ {r : ℝ} {c : C}, (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 r)).NeBot →
        r ∉ Ioo (0 : ℝ) 1 → Tendsto u (comap Subtype.val (𝓝 r)) (cusp c) →
        c = g • a ∨ c = g • b := fun {r c} _ hr hc => by
      by_contra! hne
      exact hc.not_tendsto ((T.disjoint_cusp _ _ hne.1).sup_right (T.disjoint_cusp _ _ hne.2))
        (((((T.tendsto_smul_cusp g ha).mono_right le_sup_left).sup
          ((T.tendsto_smul_cusp g hb).mono_right le_sup_right)).comp
            ((φ.map_cocompact.le.trans cocompact_Ioo_le).trans'
              (map_mono (comap_le_cocompact_Ioo hr)))).congr hg)
    have hvx := hc.ne_fst_snd
    rw [← hl, ← T.label_smul g, Sym2.map_mk]
    congr 1
    rcases ends neBot_comap_zero (by simp) hu0 with rfl | rfl <;>
      rcases ends neBot_comap_one (by simp) hu1 with rfl | rfl
    · exact absurd rfl hvx
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hvx

/-- **The records on a Farey set are the isotopy classes of the surface.**  Let the surface `S`
have a universal cover with its Farey set.  Two ideal triangulations of `S` with edges indexed by
`ι` are in one class when an isotopy carries each edge of the first to the edge of the second with
the same index.  The classes are in bijection with the triangulations of the Farey set: the class
of `mu` goes to the one in which a pair `s` of cusps has the index `i` exactly when a lift of the
edge `i` of `mu` joins the two cusps, that is, a path `w` in the universal cover, over an injective
run through the edge, runs at its two ends into the cusps. -/
theorem exists_equiv_isotopyClass (T : IdealTriangulation G p cusp κ) :
    ∃ e : Quot (fun mu mu' : Σ n, Surface.IdealTriangulation S (Fin n) ι =>
        mu.2.IsIsotopic mu'.2 (Equiv.refl ι)) ≃ IdealTriangulation G p cusp ι,
      ∀ mu s i, (e (Quot.mk _ mu)).label s = some i ↔ ∃ (w : Ioo (0 : ℝ) 1 → X) (a b : C),
        s = s(a, b) ∧ Continuous w ∧ Function.Injective (p ∘ w) ∧ range (p ∘ w) = mu.2.edgeSet i ∧
          Tendsto w (comap Subtype.val (𝓝 0)) (cusp a) ∧
          Tendsto w (comap Subtype.val (𝓝 1)) (cusp b) := by
  choose L hL using fun mu : Σ n, Surface.IdealTriangulation S (Fin n) ι =>
    exists_isGeometricLift_of_farey T mu.2
  have hiff : ∀ mu mu', mu.2.IsIsotopic mu'.2 (Equiv.refl ι) ↔ L mu = L mu' := fun mu mu' =>
    (isIsotopic_iff_eq_reindex (hL mu) (hL mu') (Equiv.refl ι)).trans
      (by rw [show (L mu').reindex (Equiv.refl ι) = L mu' from
        ext_label (funext fun s => congrFun Option.map_id _)])
  refine ⟨Equiv.ofBijective (Quot.lift L fun mu mu' h => (hiff mu mu').1 h) ⟨?_, fun T' => ?_⟩,
    fun mu s i => label_eq_some_iff_exists_lift (hL mu) s i⟩
  · rintro ⟨mu⟩ ⟨mu'⟩ h
    exact Quot.sound ((hiff mu mu').2 h)
  · obtain ⟨n, mu, h⟩ := exists_isGeometricLift T'
    exact ⟨Quot.mk _ ⟨n, mu⟩, (hL ⟨n, mu⟩).unique h⟩

end Checks.FareySet
