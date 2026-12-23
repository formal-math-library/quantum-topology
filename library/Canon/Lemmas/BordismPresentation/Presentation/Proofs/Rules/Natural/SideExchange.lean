/-
An isomorphism with the value of the exchange of two equal rows does not keep both sides.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SideCollapse
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.RowExchange
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SphereExchange
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.JoinFacts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Cuts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.GenusPair
import Canon.Lemmas.Surface.FirstHomology

/-!
# The exchange of equal rows crosses the neck

The value of the exchange of two equal rows passes the join as the exchange of the two summands.
So by the collapse of a side of the belt no isomorphism with this value keeps the neck and both
of its sides.

## Main results

* `Surface.IsOfType.exists_path_not_homotopic_refl`: surfaces with handles have loops.
* `BordismPresentation.StandardPiece.inter_nonempty_of_rowExchange`: the crossing.
-/

open scoped Manifold ContDiff Topology
open Set Topology CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass
open BordismPresentation.Generation

noncomputable section

universe w v u₁

namespace Surface

/-- A closed surface with a handle has at each point a loop which is not null-homotopic. -/
theorem IsOfType.exists_path_not_homotopic_refl {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsOfType S g 0 0) (hg : 1 ≤ g) (x : S) : ∃ q : Path x x, ¬ q.Homotopic (Path.refl x) := by
  by_contra h
  push Not at h
  have : Subsingleton (FundamentalGroup S x) := ⟨fun a b => by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    obtain ⟨p', rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((h p).trans (h p').symm)⟩
  have : Subsingleton (Abelianization (FundamentalGroup S x)) := ⟨fun a b => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim u v]⟩
  obtain ⟨e⟩ := hS.nonempty_addEquiv_abelianization_of_closed x
  have := congrFun (e.surjective.subsingleton.elim (fun _ => 0) fun _ => 1) ⟨0, by omega⟩
  simp at this

end Surface

namespace BordismPresentation

/-- A loop of an embedded open and closed piece which is null-homotopic in the space is
null-homotopic in the piece. -/
theorem path_homotopic_refl_of_embedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : C(X, Y)} (hj : Topology.IsEmbedding j) (hs : IsClopen (range j)) {x : X} (p : Path x x)
    (h : (p.map j.continuous).Homotopic (Path.refl (j x))) : p.Homotopic (Path.refl x) := by
  let r : Y → X := Function.extend j id fun _ => x
  have hr : ∀ v, r (j v) = v := hj.injective.extend_apply _ _
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range j
    · refine ContinuousOn.continuousAt ?_ (hs.2.mem_nhds hy)
      refine hj.continuousOn_iff.2 (continuousOn_id.congr ?_)
      rintro _ ⟨v, rfl⟩
      exact congrArg j (hr v)
    · exact (continuousAt_const (y := x)).congr (Filter.eventuallyEq_of_mem
        (hs.1.isOpen_compl.mem_nhds hy) fun z hz =>
          (Function.extend_apply' id (fun _ => x) z hz).symm)
  have := (h.map ⟨r, hrc⟩).pathCast (hr x).symm (hr x).symm
  rwa [show (((p.map j.continuous).map hrc).cast (hr x).symm (hr x).symm) = p from
      Path.ext (funext fun t => hr (p t)),
    show ((Path.refl (j x)).map hrc).cast (hr x).symm (hr x).symm = Path.refl x from
      Path.ext (funext fun _ => hr x)] at this

/-- **The sides of a belt inside an open and closed piece**: two disjoint open sets which fill
the piece off the belt are the two sides. -/
theorem Handle.IsHandlePieces.exists_beltSide_eq {L M : ClosedOrientedManifold 2}
    {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    {e : L.carrier × unitInterval → W.carrier}
    {k : unitInterval × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
    (H : IsHandlePieces W d e k) (hsep : ∀ i, d (!i) 0 ∉ connectedComponent (d i 0))
    {γ : C(Circle, M.carrier)}
    (hγ : ∀ u, W.outEnd (γ u) = k (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    {P A B : Set M.carrier} (hP : IsClopen P) (hPc : _root_.IsPreconnected P) (hγP : γ 1 ∈ P)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B) (hcov : A ∪ B = P \ range γ)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ i, A ⊆ beltSide W d e k i ∧ beltSide W d e k i \ range γ ⊆ A := by
  have hsides : ∀ z ∈ A ∪ B, ∃ i, z ∈ beltSide W d e k i \ range γ := fun z hz => by
    rw [hcov] at hz
    rcases H.mem_beltSide_of_mem_connectedComponent hγ
      (hPc.subset_connectedComponent hγP hz.1) with h | h
    exacts [⟨false, h, hz.2⟩, ⟨true, h, hz.2⟩]
  have hpick : ∀ i, ((beltSide W d e k i \ range γ) ∩ A).Nonempty →
      beltSide W d e k i \ range γ ⊆ A := fun i hi => by
    have hp := (H.isPreconnected_beltSide_diff hγ hsep i).1
    refine hp.subset_left_of_subset_union hA hB hAB (fun z hz => ?_) hi
    obtain ⟨z₀, hz₀, hz₀A⟩ := hi
    rw [hcov]
    exact ⟨hp.subset_isClopen hP ⟨z₀, hz₀, (hcov.le (.inl hz₀A)).1⟩ hz, hz.2⟩
  obtain ⟨z₀, hz₀⟩ := hAne
  obtain ⟨i, hi⟩ := hsides z₀ (.inl hz₀)
  refine ⟨i, fun z hz => ?_, hpick i ⟨z₀, hi, hz₀⟩⟩
  obtain ⟨i', hi'⟩ := hsides z (.inl hz)
  by_contra hzi
  obtain rfl : i' = !i := by
    cases i <;> cases i' <;> first | rfl | exact absurd hi'.1 hzi
  obtain ⟨y, hy⟩ := hBne
  obtain ⟨l, hl⟩ := hsides y (.inr hy)
  have : y ∈ A := by
    rcases Bool.eq_or_eq_not l i with rfl | rfl
    exacts [hpick _ ⟨z₀, hi, hz₀⟩ hl, hpick _ ⟨z, hi', hz⟩ hl]
  exact Set.disjoint_left.1 hAB this hy

/-- **An exchange of the feet crosses every parametrised belt**: a map of an open and closed
piece which keeps a curve isotopic to the belt and extends to one homotopic to `g` takes a point
of one of the parts into which the curve cuts the piece to the other. -/
theorem Handle.IsHandlePieces.inter_nonempty_of_exchange {L M : ClosedOrientedManifold 2}
    {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    {e : L.carrier × unitInterval → W.carrier}
    {k : unitInterval × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
    (H : IsHandlePieces W d e k) (hsep : ∀ i, d (!i) 0 ∉ connectedComponent (d i 0))
    {γ : C(Circle, M.carrier)}
    (hγ : ∀ u, W.outEnd (γ u) = k (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier} {hf : L.orientation.Preserves L.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hg : M.orientation.Preserves M.orientation g}
    (hc : CategoryStruct.comp (X := L) (Y := M) (Z := M) (Hom.mk W)
        (Hom.ofDiffeo g hg) =
      CategoryStruct.comp (X := L) (Y := L) (Z := M) (Hom.ofDiffeo f hf) (Hom.mk W))
    (hfx : ∀ i, f (d i 0) ∈ connectedComponent (d (!i) 0))
    (hne : ∀ i, ∀ x ∈ connectedComponent (d i 0), ∃ q : Path x x, ¬ q.Homotopic (Path.refl x))
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {Φ : C(X, M.carrier)}
    (hΦ : Topology.IsEmbedding Φ) (hΦr : IsClopen (range Φ)) (K : M.carrier ≃ₜ M.carrier)
    (hK : (ContinuousMap.id M.carrier).Homotopic (K : C(M.carrier, M.carrier))) {c F G : Set X}
    (hneck : K '' range γ = Φ '' c) (hFc : IsClosed F) (hGc : IsClosed G) (hu : F ∪ G = univ)
    (hi : F ∩ G = c) (hFne : Fᶜ.Nonempty) (hGne : Gᶜ.Nonempty) {h : X → X}
    (hinj : Function.Injective h) (hh : h '' c = c) (hgΦ : ∀ z, g (Φ z) = Φ (h z)) :
    (h '' Fᶜ ∩ Gᶜ).Nonempty := by
  have hΦo : IsOpenMap Φ := (Topology.IsOpenEmbedding.mk hΦ hΦr.2).isOpenMap
  obtain ⟨z, hz⟩ := hFne
  obtain ⟨z', hz'⟩ := hGne
  obtain ⟨i, hAi, hiA⟩ := H.exists_beltSide_eq hsep hγ (hΦr.preimage K.continuous)
    (by
      rw [← K.image_symm]
      exact (isPreconnected_range Φ.continuous).image _ K.symm.continuous.continuousOn)
    (show K (γ 1) ∈ range Φ from
      image_subset_range Φ _ (hneck ▸ mem_image_of_mem K (mem_range_self 1)))
    (A := K ⁻¹' (Φ '' Fᶜ)) (B := K ⁻¹' (Φ '' Gᶜ))
    ((hΦo _ hFc.isOpen_compl).preimage K.continuous)
    ((hΦo _ hGc.isOpen_compl).preimage K.continuous)
    ((disjoint_image_of_injective hΦ.injective (Set.disjoint_left.2 fun z hz hz' =>
      (hu.symm ▸ mem_univ z : z ∈ F ∪ G).elim hz hz')).preimage _)
    (by
      rw [← preimage_union, ← image_union, ← compl_inter, hi, compl_eq_univ_sdiff,
        image_sdiff hΦ.injective, image_univ, ← hneck, preimage_sdiff, Homeomorph.preimage_image])
    ⟨K.symm (Φ z), z, hz, (K.apply_symm_apply _).symm⟩
    ⟨K.symm (Φ z'), z', hz', (K.apply_symm_apply _).symm⟩
  by_contra hside
  rw [not_nonempty_iff_eq_empty] at hside
  let g' : C(M.carrier, M.carrier) :=
    ⟨fun z => K.symm (g (K z)), K.symm.continuous.comp (g.continuous.comp K.continuous)⟩
  have hKs : (K.symm : C(M.carrier, M.carrier)).Homotopic (ContinuousMap.id _) := by
    have := (ContinuousMap.Homotopic.refl (K.symm : C(M.carrier, M.carrier))).comp hK
    rwa [ContinuousMap.comp_id, Homeomorph.symm_comp_toContinuousMap] at this
  have hg' : (g.toHomeomorph : C(M.carrier, M.carrier)).Homotopic g' := by
    have := hKs.symm.comp
      ((ContinuousMap.Homotopic.refl (g.toHomeomorph : C(M.carrier, M.carrier))).comp hK)
    rwa [ContinuousMap.comp_id, ContinuousMap.id_comp] at this
  obtain ⟨y, hy, hy'⟩ := H.exists_apply_notMem_beltSide hsep hc hfx hne g' hg' i
  refine hy' ?_
  by_cases hyγ : y ∈ range γ
  · obtain ⟨n, hn, e'⟩ := hneck.le (mem_image_of_mem K hyγ)
    obtain ⟨p, hp, e''⟩ := hneck.ge (mem_image_of_mem Φ (hh.le (mem_image_of_mem h hn)))
    have hgy : g' y = p := by
      show K.symm (g (K y)) = p
      rw [← e', hgΦ, ← e'', Homeomorph.symm_apply_apply]
    rw [hgy]
    exact ((H.beltSide_inter hsep hγ i).ge hp).1
  · obtain ⟨n, hn, e'⟩ := hiA ⟨hy, hyγ⟩
    refine hAi ⟨h n, fun hnF => ?_, ?_⟩
    · have hnG : h n ∈ G := by_contra fun hnG => hside.le ⟨mem_image_of_mem h hn, hnG⟩
      obtain ⟨m, hm, hmn⟩ := hh.ge (hi.le ⟨hnF, hnG⟩)
      exact hn (hinj hmn ▸ (hi.ge hm).1)
    · show Φ (h n) = K (K.symm (g (K y)))
      rw [Homeomorph.apply_symm_apply, ← e', hgΦ]

namespace StandardPiece

open Generation MappingClass Surgery
open BordismPresentation.Model
open StandardAction (IsComponentAction componentMod)

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput} (hI : I.IsCircleInput)
  {ρ : ∀ g, componentMod (builtModel hI.isAnomalyFree_data) g →*
    Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction (builtModel hI.isAnomalyFree_data) φ ρ)
  {b : Aut (torus (dataOfModel φ))} (hb : b.hom = (dataOfModel φ).dehnTwistA)
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    g).toHandleData.IsClosedHandleTwists g)
  (hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ u, HEq (ρ g u).hom
    ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.chainTwist i).hom)

include H hb hT hrow in
/-- An isomorphism with the value of the exchange of equal rows and an exchange of the summands
commute with the join. -/
theorem exists_comm_of_rowExchange (a : ℕ)
    (h : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (a + a))
      (componentValue (builtModel hI.isAnomalyFree_data) (a + a)))
    (hq : HEq (ρ _ (QuotientGroup.mk (toMember h))).hom
      (JoinSwap.rowExchange (isAnomalyFree_dataOfModel φ).1.1 a a)) :
    ∃ sq : CollarDiffeo (closedValue (builtModel hI.isAnomalyFree_data) [a, a])
        (closedValue (builtModel hI.isAnomalyFree_data) [a, a]),
      (∀ v, sq (glueL (componentValue (builtModel hI.isAnomalyFree_data) a)
          (closedValue (builtModel hI.isAnomalyFree_data) [a]) v) =
        glueR (componentValue (builtModel hI.isAnomalyFree_data) a)
          (closedValue (builtModel hI.isAnomalyFree_data) [a])
          (glueL (componentValue (builtModel hI.isAnomalyFree_data) a)
            (closedValue (builtModel hI.isAnomalyFree_data) []) v)) ∧
      Cell.cls (builtModel hI.isAnomalyFree_data) (.join a a []) ≫
          Hom.ofDiffeo (M := standardSurface (builtModel hI.isAnomalyFree_data) [a + a])
            (N := standardSurface (builtModel hI.isAnomalyFree_data) [a + a])
            (surfaceDiffeo (glueDiffeo h
              (CollarDiffeo.refl (closedValue (builtModel hI.isAnomalyFree_data) []))))
            (preserves_surfaceDiffeo _) =
        Hom.ofDiffeo (M := standardSurface (builtModel hI.isAnomalyFree_data) [a, a])
            (N := standardSurface (builtModel hI.isAnomalyFree_data) [a, a])
            (surfaceDiffeo sq) (preserves_surfaceDiffeo _) ≫
          Cell.cls (builtModel hI.isAnomalyFree_data) (.join a a []) := by
  obtain ⟨s₀, hs₀, t, ht, hsv, htv, hj, -⟩ := exists_mapValue_exchange H hb hT hrow a a []
  obtain ⟨sq, hsq, hsqv⟩ := exists_map_swapHead H a a []
  have key : ∀ {X X' C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {y : X ⟶ X} {y' : X' ⟶ X'}, X = X' → C = C' → HEq y y' → HEq (y ▷ C) (y' ▷ C') := by
    rintro _ _ _ _ _ _ rfl rfl h
    rw [eq_of_heq h]
  have keyβ : ∀ {X X' C C' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit},
      X = X' → C = C' →
      HEq ((α_ X X C).inv ≫
          ((Canon.SymmetricMonoidalBicategory.endUnitBraiding X X).hom ▷ C) ≫ (α_ X X C).hom)
        ((α_ X' X' C').inv ≫
          ((Canon.SymmetricMonoidalBicategory.endUnitBraiding X' X').hom ▷ C') ≫
            (α_ X' X' C').hom) := by
    rintro _ _ _ _ rfl rfl
    rfl
  have es := eq_of_heq (hsv.trans ((keyβ (sentence_closedComponent_model φ a)
    (sentence_closedStandard_model φ []).symm).trans (heq_of_eq hsqv.symm)))
  have et := (eq_of_heq (htv.trans (key (sentence_closedComponent_model φ (a + a))
      (sentence_closedStandard_model φ []).symm hq.symm))).trans
    (((mapValue_glue H (A := []) (B := []) h
      (CollarDiffeo.refl (closedValue (builtModel hI.isAnomalyFree_data) []))
      (collarDiffeo_surfaceDiffeo _)).trans
      (congrArg _ (congrArg _ (mapValue_surfaceDiffeo_refl H [])))).trans
        ((congrArg _ (whiskerLeft_id _ _)).trans (Category.comp_id _))).symm
  exact ⟨sq, hsq, comm_of_value H (Cell.toClass_cls _ (.join a a []))
    (Cell.toClass_cls _ (.join a a []))
    ((congrArg (CategoryStruct.comp _) et).symm.trans
      (hj.trans (congrArg (CategoryStruct.comp · _) es)))⟩

include H in
/-- The exchange of two summands exchanges the components of two feet which lie in them; these
components have loops. -/
theorem feet_facts {a : ℕ} (ha : 1 ≤ a)
    {sq : CollarDiffeo (closedValue (builtModel hI.isAnomalyFree_data) [a, a])
      (closedValue (builtModel hI.isAnomalyFree_data) [a, a])}
    (hsq : ∀ v, sq (glueL (componentValue (builtModel hI.isAnomalyFree_data) a)
        (closedValue (builtModel hI.isAnomalyFree_data) [a]) v) =
      glueR (componentValue (builtModel hI.isAnomalyFree_data) a)
        (closedValue (builtModel hI.isAnomalyFree_data) [a])
        (glueL (componentValue (builtModel hI.isAnomalyFree_data) a)
          (closedValue (builtModel hI.isAnomalyFree_data) []) v))
    {d : Bool → EuclideanSpace ℝ (Fin 2) →
      (standardSurface (builtModel hI.isAnomalyFree_data) [a, a]).carrier}
    (hfalse : ∃ w, d false 0 = surfaceEquiv (closedValue (builtModel hI.isAnomalyFree_data) [a, a])
      (glueL (componentValue (builtModel hI.isAnomalyFree_data) a)
        (closedValue (builtModel hI.isAnomalyFree_data) [a]) w))
    (htrue : ∃ w, d true 0 = surfaceEquiv (closedValue (builtModel hI.isAnomalyFree_data) [a, a])
      (glueR (componentValue (builtModel hI.isAnomalyFree_data) a)
        (closedValue (builtModel hI.isAnomalyFree_data) [a])
        (glueL (componentValue (builtModel hI.isAnomalyFree_data) a)
          (closedValue (builtModel hI.isAnomalyFree_data) []) w))) :
    (∀ i, d (!i) 0 ∉ connectedComponent (d i 0)) ∧
      (∀ i, surfaceDiffeo sq (d i 0) ∈ connectedComponent (d (!i) 0)) ∧
      ∀ i, ∀ x ∈ connectedComponent (d i 0), ∃ q : Path x x, ¬ q.Homotopic (Path.refl x) := by
  let φ₀ := builtModel hI.isAnomalyFree_data
  obtain ⟨w, hw⟩ := hfalse
  obtain ⟨w', hw'⟩ := htrue
  let f : (standardSurface φ₀ [a, a]).carrier ≃ₜ (standardSurface φ₀ [a, a]).carrier :=
    (surfaceDiffeo sq).toHomeomorph
  let j : Bool → C((componentValue φ₀ a).carrier, (standardSurface φ₀ [a, a]).carrier) := fun i =>
    bif i then ⟨fun v => f (inFirst (componentValue φ₀ a) (closedValue φ₀ [a]) v),
      f.continuous.comp (inFirst _ _).continuous⟩
    else inFirst (componentValue φ₀ a) (closedValue φ₀ [a])
  have hje : ∀ i, Topology.IsEmbedding (j i) := by
    rintro (_ | _)
    exacts [isEmbedding_inFirst _ _, f.isEmbedding.comp (isEmbedding_inFirst _ _)]
  have hjc : ∀ i, IsClopen (range (j i)) := by
    rintro (_ | _)
    · exact isClopen_range_inFirst _ _
    · exact (congrArg IsClopen (range_comp f (inFirst (componentValue φ₀ a)
          (closedValue φ₀ [a])))).mpr ⟨f.isClosed_image.2 (isClopen_range_inFirst _ _).1,
        f.isOpen_image.2 (isClopen_range_inFirst _ _).2⟩
  have hjt : ∀ v, j true v = surfaceEquiv (closedValue φ₀ [a, a]) (glueR (componentValue φ₀ a)
      (closedValue φ₀ [a]) (glueL (componentValue φ₀ a) (closedValue φ₀ []) v)) := fun v => by
    refine congrArg (surfaceEquiv _) ?_
    exact (congrArg sq ((surfaceEquiv _).symm_apply_apply _)).trans (hsq v)
  have hd : ∀ i, d i 0 ∈ range (j i) := by
    rintro (_ | _)
    exacts [⟨w, hw.symm⟩, ⟨w', (hjt w').trans hw'.symm⟩]
  have : PreconnectedSpace (componentValue φ₀ a).carrier :=
    (H.isOfType a).connectedSpace.toPreconnectedSpace
  have hcomp : ∀ i, connectedComponent (d i 0) = range (j i) := fun i =>
    ((hjc i).connectedComponent_subset (hd i)).antisymm
      ((isPreconnected_range (j i).continuous).subset_connectedComponent (hd i))
  have hjdis : ∀ u v, j false u ≠ j true v := fun u v e => by
    rw [hjt] at e
    exact glueL_ne_glueR _ _ u _ ((surfaceEquiv _).injective e)
  refine ⟨fun i hi => ?_, ?_, fun i x hx => ?_⟩
  · obtain ⟨u, hu⟩ := hcomp i ▸ hi
    obtain ⟨v, hv⟩ := hd (!i)
    cases i
    exacts [hjdis u v (hu.trans hv.symm), hjdis v u (hv.trans hu.symm)]
  · rintro (_ | _) <;> rw [hcomp]
    · exact ⟨w, congrArg f hw.symm⟩
    · have : IsEmpty (closedValue φ₀ []).carrier := isEmpty_closedStandard_nil
      obtain ⟨z, hz⟩ := (surfaceEquiv (closedValue φ₀ [a, a])).surjective (f (d true 0))
      rcases glue_cases (componentValue φ₀ a) (closedValue φ₀ [a]) z with ⟨u, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨u, hz⟩
      rcases glue_cases (componentValue φ₀ a) (closedValue φ₀ []) y with ⟨u, rfl⟩ | ⟨y', rfl⟩
      · obtain ⟨v, hv⟩ := hd true
        have e' : d true 0 = j false u := f.injective (hz.symm.trans (hjt u).symm)
        exact absurd (e'.symm.trans hv.symm) (hjdis u v)
      · exact isEmptyElim y'
  · obtain ⟨v, rfl⟩ := hcomp i ▸ hx
    obtain ⟨q, hq⟩ := (H.isOfType a).exists_path_not_homotopic_refl ha v
    exact ⟨q.map (j i).continuous, fun h' =>
      hq (path_homotopic_refl_of_embedding (hje i) (hjc i) q h')⟩

include H hb hT hrow in
/-- **The exchange of equal rows crosses the neck**: an isomorphism with this value which keeps
the neck takes some point of one side to the other. -/
theorem inter_nonempty_of_rowExchange {a : ℕ} (ha : 1 ≤ a)
    (h : CollarDiffeo (componentValue (builtModel hI.isAnomalyFree_data) (a + a))
      (componentValue (builtModel hI.isAnomalyFree_data) (a + a)))
    (hq : HEq (ρ _ (QuotientGroup.mk (toMember h))).hom
      (JoinSwap.rowExchange (isAnomalyFree_dataOfModel φ).1.1 a a))
    (hh : h '' componentNeck I a a = componentNeck I a a)
    {F G : Set (componentValue (builtModel hI.isAnomalyFree_data) (a + a)).carrier}
    (hcut : Separating.IsCut (componentValue (builtModel hI.isAnomalyFree_data) (a + a))
      (componentNeck I a a) F G)
    (hF : ∀ j : Fin (a + a), a ≤ j → range (componentHandle I _ j) ⊆ F)
    (hG : ∀ j : Fin (a + a), (j : ℕ) < a → range (componentHandle I _ j) ⊆ G) :
    (h '' Fᶜ ∩ Gᶜ).Nonempty := by
  let φ₀ := builtModel hI.isAnomalyFree_data
  obtain ⟨sq, hsq, hc⟩ := exists_comm_of_rowExchange hI H hb hT hrow a h hq
  obtain ⟨W, d, hxW, -, hW, -, hfalse, htrue, K, hKc, hK0, -, hK⟩ :=
    joinBelt_spec hI hI.isAnomalyFree_data a a []
  obtain ⟨hsep, hfx, hne⟩ := feet_facts hI H ha hsq hfalse htrue
  obtain ⟨e, k, Hp, hγ⟩ := hW.exists_pieces
  replace hc := (congrArg (CategoryStruct.comp · _) hxW).symm.trans
    (hc.trans (congrArg (CategoryStruct.comp _) hxW))
  set γ := joinBelt hI hI.isAnomalyFree_data a a []
  let S := componentValue φ₀ (a + a)
  let Φ := inFirst S (closedValue φ₀ [])
  -- points of the two sides off the neck
  have hpoint : ∀ {i : Fin (a + a)} {P Q : Set S.carrier},
      range (componentHandle I _ i) ⊆ Q → P ∩ Q ⊆ componentNeck I a a → Pᶜ.Nonempty := fun {i P Q}
    hQ hPQ => by
    obtain ⟨v, hv⟩ := (isSimpleClosedCurve_handleMeridian (W := I.mul) (t := collarWidth / 2)
      ).isConnected.nonempty
    exact ⟨componentHandle I _ i v, fun hP => Set.disjoint_left.1
      (disjoint_componentNeck (isInteriorPoint_handleMeridian (half_pos collarWidth_mem.1)))
        (mem_image_of_mem _ hv) (hPQ ⟨hP, hQ (mem_range_self v)⟩)⟩
  have : PreconnectedSpace S.carrier := (H.isOfType (a + a)).connectedSpace.toPreconnectedSpace
  exact Hp.inter_nonempty_of_exchange hsep hγ hc hfx hne (Φ := Φ)
    (isEmbedding_inFirst S (closedValue φ₀ [])) (isClopen_range_inFirst S (closedValue φ₀ []))
    (K 1) ⟨{
      toFun := fun p => K p.1 p.2
      continuous_toFun := hKc
      map_zero_left := fun z => by simp [hK0]; rfl
      map_one_left := fun z => rfl }⟩
    (hK.trans (image_comp _ _ _).symm) hcut.isClosed_upper hcut.isClosed_lower hcut.union_eq
    hcut.inter_eq (hpoint (P := F) (hG ⟨0, by omega⟩ (by simp; omega)) hcut.inter_eq.le)
    (hpoint (P := G) (hF ⟨a, by omega⟩ le_rfl) ((inter_comm G F).trans hcut.inter_eq).le)
    h.toDiffeomorph.injective hh fun z => congrArg (surfaceEquiv _)
      ((congrArg (glueDiffeo h (CollarDiffeo.refl (closedValue φ₀ [])))
        ((surfaceEquiv _).symm_apply_apply _)).trans
          (glueDiffeo_glueL h (CollarDiffeo.refl (closedValue φ₀ [])) z))

end StandardPiece

end BordismPresentation
