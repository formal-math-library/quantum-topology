/-
Compact Hausdorff spaces are diamonds, and the totally disconnected ones are locally spatial.
-/
import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.Diamond
import Mathlib.Condensed.TopComparison
import Mathlib.Topology.Category.Profinite.EffectiveEpi
import Mathlib.Topology.Compactification.StoneCech

/-!
# Compact Hausdorff spaces as diamonds

On the v-site of profinite sets, the sheaf `S ↦ C(S, X)` of a compact Hausdorff space `X` is a
diamond: `X` is a quotient of a profinite set by a closed equivalence relation. An open subsheaf
consists of the maps to an open subset of `X`, which is compact if the subsheaf is quasicompact. So
the diamond is locally spatial only if the open and closed subsets separate the points of `X`.

## Main results

* `ComplementaryLemmas.CompactDiamond.isDiamond_continuousMaps`
* `ComplementaryLemmas.CompactDiamond.isLocallySpatialDiamond_iff`: the diamond of `X` is locally
  spatial exactly if `X` is totally disconnected.
* `ComplementaryLemmas.CompactDiamond.not_isLocallySpatialDiamond_unitInterval`
-/

open CategoryTheory Opposite Limits Topology AlgebraicGeometry.Perfectoid PerfdData

namespace ComplementaryLemmas.CompactDiamond

open Diamond ProfiniteVSite

/-- The continuous maps from profinite sets to a topological space. -/
abbrev continuousMaps (X : Type) [TopologicalSpace X] : Profinite.{0}ᵒᵖ ⥤ Type :=
  ContinuousMap.yonedaPresheaf Profinite.toTopCat.{0} X

/-- A point of the space as a map from the one-point space. -/
abbrev constMap {X : Type} [TopologicalSpace X] (x : X) :
    (continuousMaps X).obj (op (Profinite.of PUnit.{1})) :=
  ContinuousMap.const _ x

variable {K : Type} [TopologicalSpace K] [CommRing K] [IsTopologicalRing K]

variable (K) in
/-- The v-topology of profinite sets is the coherent topology. -/
theorem vTopology_eq : (perfdData K).vTopology = coherentTopology Profinite.{0} := by
  ext T R
  rw [mem_vTopology_iff, coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily]
  refine exists_congr fun ι => exists_congr fun _ => exists_congr fun X => exists_congr fun g => ?_
  have h := (Profinite.effectiveEpiFamily_tfae X g).out 0 2
  rw [and_comm, h]

/-- Every cover of the one-point space splits. -/
theorem id_mem_of_mem_vTopology {R : Sieve (Profinite.of PUnit.{1})}
    (h : R ∈ (perfdData K).vTopology _) : R (𝟙 _) := by
  obtain ⟨ι, _, Y, g, hg, hs⟩ := exists_finite_of_mem_vTopology h
  obtain ⟨i, y, -⟩ := hs PUnit.unit
  have h1 : point y ≫ g i = 𝟙 _ := rfl
  exact h1 ▸ R.downward_closed (hg i) _

/-- The points at which a section lies in an open subpresheaf form an open set. -/
theorem isOpen_of_isOpenSubfunctor {F : Profinite.{0}ᵒᵖ ⥤ Type} {G : Subfunctor F}
    (hG : (perfdData K).IsOpenSubfunctor G) {T : Profinite.{0}} (s : F.obj (op T)) :
    IsOpen {t : T | F.map (point t).op s ∈ G.obj (op (Profinite.of PUnit.{1}))} := by
  obtain ⟨U, hU, h⟩ := hG T s
  have h1 : {t : T | F.map (point t).op s ∈ G.obj (op (Profinite.of PUnit.{1}))} = U := by
    ext t
    exact (h _ (point t)).trans (Set.range_subset_iff.trans ⟨fun h => h PUnit.unit, fun h _ => h⟩)
  exact h1 ▸ hU

variable {X : Type} [TopologicalSpace X]

variable (K X) in
/-- The continuous maps from profinite sets to a topological space form a sheaf. -/
theorem isSheaf_continuousMaps : Presheaf.IsSheaf (perfdData K).vTopology (continuousMaps X) := by
  rw [vTopology_eq]
  exact (TopCat.toSheafCompHausLike.{0, 0} (fun Y => TotallyDisconnectedSpace Y) (TopCat.of X)
    fun _ _ f _ => (Profinite.epi_iff_surjective f).1 inferInstance).property

/-- The values of a quasicompact presheaf over a topological space form a compact set. -/
theorem isCompact_values {F : Profinite.{0}ᵒᵖ ⥤ Type} (hF : (perfdData K).IsQuasiCompact F)
    (m : F ⟶ continuousMaps X) :
    IsCompact {x : X | ∃ s : F.obj (op (Profinite.of PUnit.{1})), m.app _ s = constMap x} := by
  obtain ⟨κ, _, Y, y, hy⟩ := exists_jointlyCovers hF
  let φ (k : κ) : C(Y k, X) := m.app _ (y k)
  have h1 : {x : X | ∃ s : F.obj (op (Profinite.of PUnit.{1})), m.app _ s = constMap x} =
      ⋃ k, Set.range (φ k) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨k, h, hk⟩ := exists_of_generate (id_mem_of_mem_vTopology (hy _ s))
      refine ⟨k, h PUnit.unit, ?_⟩
      have h2 : m.app _ (F.map h.op (y k)) = constMap x := by
        rw [hk, op_id, F.map_id_apply, hs]
      rw [NatTrans.naturality_apply] at h2
      exact congrArg (fun u : C(Profinite.of PUnit.{1}, X) => u PUnit.unit) h2
    · rintro ⟨k, z, rfl⟩
      refine ⟨F.map (point z).op (y k), ?_⟩
      rw [NatTrans.naturality_apply]
      rfl
  rw [h1]
  exact isCompact_iUnion fun k => isCompact_range (φ k).continuous

section CompactHausdorff

variable [CompactSpace X] [T2Space X]

variable (X) in
/-- The projection to `X` from the Stone–Čech compactification of the discrete space on its
points. -/
noncomputable def ofUltrafilter : C(Ultrafilter X, X) :=
  ⟨Ultrafilter.extend id, continuous_ultrafilter_extend id⟩

variable (X) in
/-- This projection is surjective. -/
theorem surjective_ofUltrafilter : Function.Surjective (ofUltrafilter X) :=
  fun x => ⟨pure x, ultrafilter_extend_pure id x⟩

variable (K X) in
/-- **Compact Hausdorff spaces are diamonds.** -/
theorem isDiamond_continuousMaps : IsDiamond (perfdData K) (continuousMaps X) := by
  let β := ofUltrafilter X
  let E : Set (Ultrafilter X × Ultrafilter X) := {p | β p.1 = β p.2}
  have : CompactSpace E := isCompact_iff_compactSpace.1
    (isClosed_eq (β.continuous.comp continuous_fst) (β.continuous.comp continuous_snd)).isCompact
  let s : Profinite.of E ⟶ Profinite.of (Ultrafilter X) :=
    CompHausLike.ofHom _ ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  let t : Profinite.of E ⟶ Profinite.of (Ultrafilter X) :=
    CompHausLike.ofHom _ ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
  let π : yoneda.obj (Profinite.of (Ultrafilter X)) ⟶ continuousMaps X := yonedaEquiv.symm β
  refine ⟨?_, Profinite.of (Ultrafilter X), Profinite.of E, s, t, π, isProEtale s, isProEtale t,
    .of_forall_isPullback_app fun T => ?_, ⟨fun {T} x => ?_⟩⟩
  · rw [proEtaleTopology_eq, ← isSheaf_iff_isSheaf_of_type]
    exact isSheaf_continuousMaps K X
  · rw [Types.isPullback_iff]
    refine ⟨?_, fun a b h => ?_, fun a b h => ?_⟩
    · ext a
      let a' : T.unop ⟶ Profinite.of E := a
      exact ContinuousMap.ext fun w => (a' w).2
    · exact ConcreteCategory.hom_ext (C := Profinite) _ _ fun w => Subtype.ext (Prod.ext
        (congrArg (fun u : T.unop ⟶ Profinite.of (Ultrafilter X) => u w) h.1)
        (congrArg (fun u : T.unop ⟶ Profinite.of (Ultrafilter X) => u w) h.2))
    · let a' : T.unop ⟶ Profinite.of (Ultrafilter X) := a
      let b' : T.unop ⟶ Profinite.of (Ultrafilter X) := b
      let c : T.unop ⟶ Profinite.of E := CompHausLike.ofHom _
        ⟨fun w => ⟨(a' w, b' w), congrArg (fun u : C(T.unop, X) => u w) h⟩,
          ((ConcreteCategory.hom a').continuous.prodMk
            (ConcreteCategory.hom b').continuous).subtype_mk _⟩
      exact ⟨c, rfl, rfl⟩
  · rw [proEtaleTopology_eq]
    let x' : C(T, X) := x
    let W : Set (T × Ultrafilter X) := {p | x' p.1 = β p.2}
    have : CompactSpace W := isCompact_iff_compactSpace.1
      (isClosed_eq (x'.continuous.comp continuous_fst) (β.continuous.comp continuous_snd)).isCompact
    let a : Profinite.of W ⟶ T :=
      CompHausLike.ofHom _ ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
    let b : Profinite.of W ⟶ Profinite.of (Ultrafilter X) :=
      CompHausLike.ofHom _ ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
    refine mem_vTopology_of_finite (ι := Unit) (fun _ => a)
      (fun _ => ⟨b, ContinuousMap.ext fun w => w.2.symm⟩) fun t => ?_
    obtain ⟨u, hu⟩ := surjective_ofUltrafilter X (x' t)
    exact ⟨(), ⟨(t, u), hu.symm⟩, rfl⟩

/-- The points of an open subsheaf form an open subset. -/
theorem isOpen_points {G : Subfunctor (continuousMaps X)} (hG : (perfdData K).IsOpenSubfunctor G) :
    IsOpen {x : X | constMap x ∈ G.obj (op _)} :=
  ((ofUltrafilter X).continuous.isClosedMap.isQuotientMap (ofUltrafilter X).continuous
    (surjective_ofUltrafilter X)).isOpen_preimage.1
      (isOpen_of_isOpenSubfunctor hG (T := Profinite.of (Ultrafilter X)) (ofUltrafilter X))

/-- If the sheaf of a compact Hausdorff space is locally spatial, then the space is totally
disconnected. -/
theorem totallyDisconnectedSpace_of_isLocallySpatial
    (h : (perfdData K).IsLocallySpatial (continuousMaps X)) : TotallyDisconnectedSpace X := by
  obtain ⟨-, S, hS, hST⟩ := h
  have hc {x y : X} (h : constMap x = constMap y) : x = y :=
    congrArg (fun u : C(Profinite.of PUnit.{1}, X) => u PUnit.unit) h
  suffices TotallySeparatedSpace X from inferInstance
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => ?_
  -- an open spatial subsheaf that contains `x`
  obtain ⟨G, hGS, hxG⟩ : ∃ G ∈ S, constMap x ∈ G.obj (op _) := by
    have h1 : constMap x ∈ ((sSup S).sheafify (perfdData K).vTopology).obj (op _) := hST ▸ trivial
    have h2 : (continuousMaps X).map (𝟙 _) (constMap x) ∈ (sSup S).obj (op _) :=
      id_mem_of_mem_vTopology h1
    rw [Functor.map_id_apply, Subfunctor.sSup_obj] at h2
    simpa using h2
  obtain ⟨hGo, -, -, -, Y, f, hf, hB⟩ := hS G hGS
  let φ : C(Y, X) := (f.app (op Y) (𝟙 Y)).1
  have hφ {T : Profinite.{0}} (g : T ⟶ Y) :
      f.app (op T) g = G.toFunctor.map g.op (f.app (op Y) (𝟙 Y)) := by
    rw [← NatTrans.naturality_apply]
    exact congrArg (f.app (op T)) (Category.comp_id g).symm
  have hφ' (z : Y) : (f.app (op _) (point z)).1 = constMap (φ z) := by
    rw [hφ]
    rfl
  -- every point of it comes from `Y`
  have hs (z : X) (hz : constMap z ∈ G.obj (op _)) : ∃ a : Y, φ a = z := by
    obtain ⟨g, hg⟩ := id_mem_of_mem_vTopology
      (hf.1 (U := Profinite.of PUnit.{1}) (⟨constMap z, hz⟩ : G.toFunctor.obj (op _)))
    let g' : Profinite.of PUnit.{1} ⟶ Y := g
    refine ⟨g' PUnit.unit, hc ?_⟩
    rw [← hφ']
    exact congrArg Subtype.val (hg.trans (G.toFunctor.map_id_apply _ _))
  -- a quasicompact open subsheaf of it that contains `x` and not `y`
  obtain ⟨a, rfl⟩ := hs x hxG
  let q : (perfdData K).UnderlyingSpace f → X := Quot.lift φ (by
    rintro _ _ ⟨T, t, g, g', h, rfl, rfl⟩
    rw [hφ g, hφ g'] at h
    exact congrArg (fun u : C(T, X) => u t) (congrArg Subtype.val h))
  have hq : Continuous q := continuous_quot_lift _ φ.continuous
  obtain ⟨_, ⟨H, hHo, hH, rfl⟩, haH, hHy⟩ := hB.exists_subset_of_mem_open
    (show Quot.mk _ a ∈ q ⁻¹' {y}ᶜ from hxy) (isOpen_compl_singleton.preimage hq)
  -- its points form an open and closed subset
  let A : Set X := {z | ∃ s : H.toFunctor.obj (op _), (H.ι ≫ G.ι).app _ s = constMap z}
  have hA : IsCompact A := isCompact_values hH _
  have hA' (b : Y) : φ b ∈ A ↔ f.app _ (point b) ∈ H.obj (op _) :=
    ⟨fun ⟨s, h⟩ => by
      have h1 : s.1 = f.app _ (point b) := Subtype.ext (h.trans (hφ' b).symm)
      exact h1 ▸ s.2, fun h => ⟨⟨_, h⟩, hφ' b⟩⟩
  have hAG {z : X} : z ∈ A → constMap z ∈ G.obj (op _) := fun ⟨s, h⟩ => by
    have h1 : s.1.1 = constMap z := h
    exact h1 ▸ s.1.2
  refine ⟨A, ⟨hA.isClosed, ?_⟩, ?_, fun hy => ?_⟩
  · have h1 : Aᶜ = {z | constMap z ∈ G.obj (op _)}ᶜ ∪
        φ '' {b | f.app _ (point b) ∈ H.obj (op _)}ᶜ := by
      ext z
      constructor
      · intro hz
        by_cases h : constMap z ∈ G.obj (op _)
        · obtain ⟨b, rfl⟩ := hs z h
          exact .inr ⟨b, fun h2 => hz ((hA' b).2 h2), rfl⟩
        · exact .inl h
      · rintro (h | ⟨b, hb, rfl⟩)
        · exact fun h1 => h (hAG h1)
        · exact fun h => hb ((hA' b).1 h)
    rw [← isClosed_compl_iff, h1]
    refine (isOpen_points hGo).isClosed_compl.union
      ((IsOpen.isClosed_compl ?_).isCompact.image φ.continuous).isClosed
    have h2 := isOpen_of_isOpenSubfunctor hHo (f.app (op Y) (𝟙 Y))
    simp only [← hφ] at h2
    exact h2
  · obtain ⟨_, ⟨T, t, g, rfl, hg⟩, hb⟩ := haH
    have h0 : φ (g t) = φ a := congrArg q hb
    rw [← h0]
    refine (hA' _).2 ?_
    have h1 := H.map (point t).op hg
    rw [Set.mem_preimage, ← NatTrans.naturality_apply] at h1
    exact h1
  · obtain ⟨b, rfl⟩ := hs y (hAG hy)
    exact hHy ⟨b, ⟨Profinite.of PUnit, PUnit.unit, point b, rfl, (hA' b).1 hy⟩, rfl⟩ rfl

variable (K X) in
/-- **A compact Hausdorff space is a locally spatial diamond exactly if it is totally
disconnected.** -/
theorem isLocallySpatialDiamond_iff :
    IsLocallySpatialDiamond (perfdData K) (continuousMaps X) ↔ TotallyDisconnectedSpace X := by
  refine ⟨fun h => totallyDisconnectedSpace_of_isLocallySpatial h.2, fun _ =>
    ⟨isDiamond_continuousMaps K X, isSheaf_continuousMaps K X, {⊤}, ?_, ?_⟩⟩
  · rintro _ rfl
    let e : yoneda.obj (Profinite.of X) ≅ continuousMaps X :=
      NatIso.ofComponents (fun T => Equiv.toIso ⟨fun g => ConcreteCategory.hom g,
        fun g => CompHausLike.ofHom _ g, fun _ => rfl, fun _ => rfl⟩) fun _ => rfl
    have : IsIso (⊤ : Subfunctor (continuousMaps X)).ι := inferInstance
    exact ⟨fun _ _ => ⟨Set.univ, isOpen_univ, fun _ _ => iff_of_true trivial (Set.subset_univ _)⟩,
      isSpatial_of_iso (e ≪≫ (asIso (⊤ : Subfunctor (continuousMaps X)).ι).symm)⟩
  · rw [sSup_singleton]
    exact top_le_iff.1 (Subfunctor.le_sheafify _ _)

end CompactHausdorff

variable (K) in
/-- The diamond of the unit interval is not locally spatial. -/
theorem not_isLocallySpatialDiamond_unitInterval :
    ¬ IsLocallySpatialDiamond (perfdData K) (continuousMaps unitInterval) := by
  rw [isLocallySpatialDiamond_iff]
  exact fun h => zero_ne_one (α := unitInterval)
    (isPreconnected_univ.subsingleton (Set.mem_univ _) (Set.mem_univ _))

end ComplementaryLemmas.CompactDiamond
