/-
Homotopies of compact surfaces relative to the boundary and the marked points give smooth isotopies.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothClass
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Homotopic
import Canon.Lemmas.Checks.Surface.Proofs.MappingClassComponents
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.MarkedPoints
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Rigidity
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.InteriorConnected
import Canon.Lemmas.Surface.PointPush.Unique
import Canon.Lemmas.Surface.SphereType
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Topology.SphereMarkedInvolution
import Canon.Lemmas.Topology.SquarePath

/-!
# Isotopies of surfaces with boundary and marked points

On a compact surface with boundary and marked points, let a diffeomorphism be homotopic to the
identity relative to the boundary and the marked points, and let the homotopy keep the complement of
the marked points.  Then the diffeomorphism is smoothly isotopic to the identity.

Route: without marked points this is known.  On a surface with boundary the marked points are added
one at a time.  A smooth isotopy to the identity that ignores the new point moves it around a loop.
The loop is null-homotopic in the complement of the other marked points, because the isotopy, the
homotopy and a path to the boundary bound squares.  So the new point can be pushed back
(`Surface.smoothIsotopicThrough_of_homotopic_tracks`).  On a closed surface the complement of the
marked points has negative Euler characteristic, where the theorem is known, or the surface is a
sphere with at most two marked points, where the loops are null-homotopic.

## Main results

* `Checks.MarkedIsotopy.smoothIsotopicThrough_insert`: one more marked point.
* `Checks.MarkedIsotopy.smoothIsotopicThrough_one_of_homotopy`: the theorem.
* `Checks.MarkedIsotopy.smoothIsotopicThrough_one_of_isotopic`: the same for isotopies.
* `Checks.MarkedIsotopy.mk_eq_mk_of_joined`: diffeomorphisms in one path component of `Diff⁺(S)`
  have one mapping class.
-/

open Set Function Topology Manifold TopologicalSpace Surface Published.Links.PseudoAnosov
open Checks.MappingClassComponents StableMappingClass StatementNotions.OpenModuli
open scoped Manifold ContDiff

noncomputable section

namespace Checks.MarkedIsotopy

/-- Two homotopies from the identity to one map fix a point `b`.  If one of them fixes `x` as well
and a path leads from `b` to `x`, then the track of `x` under the other is null-homotopic. -/
theorem track_homotopic_refl {X : Type*} [TopologicalSpace X] {K G : C(unitInterval × X, X)}
    {b x : X} (γ : Path b x) (hK : ∀ y, K (0, y) = y) (hG : ∀ y, G (0, y) = y)
    (hKG : ∀ y, K (1, y) = G (1, y)) (hKb : ∀ t, K (t, b) = b) (hGb : ∀ t, G (t, b) = b)
    (hGx : ∀ t, G (t, x) = x) {p : Path x x} (hp : ∀ t, p t = K (t, x)) :
    p.Homotopic (Path.refl x) := by
  let γ' : Path b x :=
    { toFun := fun u => K (1, γ u)
      continuous_toFun := by fun_prop
      source' := by rw [γ.source, hKb]
      target' := by rw [γ.target, hKG, hGx] }
  have h1 := Path.Homotopic.of_square_edges
    (⟨fun w => K (w.1, γ w.2), by fun_prop⟩ : C(unitInterval × unitInterval, X))
    (left := γ) (top := p) (bottom := Path.refl b) (right := γ') (fun u => hK _)
    (fun s => by simp [hp]) (fun s => by simp [hKb]) fun u => rfl
  have h2 := Path.Homotopic.of_square_edges
    (⟨fun w => G (w.1, γ w.2), by fun_prop⟩ : C(unitInterval × unitInterval, X))
    (left := γ) (top := Path.refl x) (bottom := Path.refl b) (right := γ') (fun u => hG _)
    (fun s => by simp [hGx]) (fun s => by simp [hGb]) fun u => (hKG _).symm
  have h3 := Path.Homotopic.Quotient.eq.2 (h1.trans h2.symm)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h3
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h4 := congrArg (fun q => (Path.Homotopic.Quotient.mk γ).symm.trans q) h3
  simpa [← Path.Homotopic.Quotient.trans_assoc] using h4

section Step

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [SigmaCompactSpace S] {o : Manifold.Orientation I S} {Q : Set S} {M : Opens S}

/-- **One more marked point.**  A diffeomorphism that is isotopic to the identity relative to the
boundary and the marked points `Q` is so relative to a further point `x` as well, if in the
complement of `Q` the isotopies between the two move `x` around null-homotopic loops. -/
theorem smoothIsotopicThrough_insert (hQ : Q.Finite) (hQi : Q ⊆ I.interior S)
    (hM : (M : Set S) = Qᶜ) {f : S ≃ₜ S} (hf : SmoothIsotopicThrough I (diffeoGroup o Q) f 1)
    {x : M} (hx : (x : S) ∈ I.interior S) (hfix : ∀ q ∈ insert (x : S) Q, f q = q)
    (h : ∀ L : C(unitInterval × M, M), (∀ y, L (0, y) = y) → (∀ y, (L (1, y) : S) = f y) →
      (∀ t, ∀ y : M, (y : S) ∈ I.boundary S → L (t, y) = y) →
      ∀ p : Path x x, (∀ t, p t = L (t, x)) → p.Homotopic (Path.refl x)) :
    SmoothIsotopicThrough I (diffeoGroup o (insert (x : S) Q)) f 1 := by
  have hf' := hf.mem_left
  obtain ⟨K, hK, hKs, hK0, rfl⟩ := hf.symm
  have hι : IsLocalDiffeomorph I I ∞ (Subtype.val : M → S) :=
    Manifold.isLocalDiffeomorph_subtype_val M
  let L (t : ℝ) : M ≃ₜ M := (K t).subtype (mem_iff_of_mem_diffeoGroup hM (hK t))
  have hLs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => L q.1 q.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => (L q.1 q.2 : S) :=
      hKs.comp (contMDiff_fst.prodMk (hι.contMDiff.comp contMDiff_snd))
    exact (hι.contMDiff_comp_iff_left (IsInducing.subtypeVal.continuous_iff.2 h1.continuous)).1 h1
  have hL0 : L 0 = 1 := Homeomorph.ext fun y => Subtype.ext (DFunLike.congr_fun hK0 (y : S))
  let LM : C(unitInterval × M, M) := ⟨fun q => L q.1 q.2, hLs.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  let p : Path x x :=
    { toFun := fun t => LM (t, x)
      continuous_toFun := by fun_prop
      source' := DFunLike.congr_fun hL0 x
      target' := Subtype.ext (hfix x (mem_insert _ _)) }
  have h1 := smoothIsotopicThrough_of_homotopic_tracks (o.restrictOpens M) x
    (((hι x).isInteriorPoint_iff (by simp)).2 hx) (F := L)
    (fun t => subtype_mem_diffeoGroup (hK t) _) hLs hL0 (F' := fun _ => 1) (fun _ => one_mem _)
    contMDiff_snd rfl (p := p) (fun _ => rfl)
    (p' := Path.refl x) (fun _ => rfl) (h LM (fun y => DFunLike.congr_fun hL0 y) (fun _ => rfl)
      (fun t y hy => Subtype.ext ((hK t).1.2 y hy)) p fun _ => rfl)
  refine smoothIsotopicThrough_one_of_opens (hQ.insert _) (insert_subset hx hQi)
    (fun y hy => hM.symm.subset fun h => hy (mem_insert_of_mem _ h)) ?_
    ⟨hf'.1, (image_congr hfix).trans (image_id _)⟩ hfix (fun _ => rfl) h1
  ext y
  refine ⟨?_, fun h => h ▸ mem_insert _ _⟩
  rintro (h | h)
  exacts [Subtype.ext h, (hM.subset y.2 h).elim]

end Step

/-- An isotopy that fixes the points of a set is a homotopy relative to the set. -/
theorem homotopicRel_of_isotopicThrough {X : Type*} [TopologicalSpace X] {B : Set X} {f k : X ≃ₜ X}
    (h : Homeomorph.IsotopicThrough (Homeomorph.fixing B) f k) :
    (f : C(X, X)).HomotopicRel k B := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  have hfix {x} (hx : x ∈ B) (t) : F (t, x) = x := by
    obtain ⟨m, hm, hmF⟩ := hF t
    exact (hmF x).symm.trans (hm x hx)
  exact ⟨⟨⟨F, h0, h1⟩, fun t x hx => (hfix hx t).trans ((hfix hx 0).symm.trans (h0 x))⟩⟩

section Boundary

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S} {g n : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A homeomorphism homotopic to the identity relative to the boundary keeps the classes of paths
between boundary points. -/
theorem keepsPaths_of_homotopicRel {f : S ≃ₜ S}
    (h : (f : C(S, S)).HomotopicRel (ContinuousMap.id S) ((𝓡∂ 2).boundary S)) : KeepsPaths f := by
  obtain ⟨F⟩ := h
  intro x hx y hy hfx hfy P
  refine (mapClass_eq_of_homotopicRel (k := ContinuousMap.id S)
    ⟨⟨F.toHomotopy, fun t z hz => F.eq_fst t ?_⟩⟩ hfx hfy rfl rfl P).trans
      (mapClass_of_forall_eq _ (fun _ => rfl) P)
  rcases hz with rfl | rfl
  exacts [hx, hy]

/-- A diffeomorphism of a surface with boundary that is homotopic to the identity relative to the
boundary is smoothly isotopic to it. -/
theorem smoothIsotopicThrough_one_of_boundary (hS : IsOfType S g (n + 1) 0) {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o (∅ : Set S))
    (h : (f : C(S, S)).HomotopicRel (ContinuousMap.id S) ((𝓡∂ 2).boundary S)) :
    SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o (∅ : Set S)) f 1 := by
  have := hS.t2Space
  have := hS.compactSpace
  obtain ⟨φ, hφ⟩ := exists_mem_nearFixing_mk_eq (QuotientGroup.mk ⟨f, hf⟩ : Mod o (∅ : Set S))
  have h1 : DiscFilling.classHom o φ = 1 := KeepsPaths.classHom_eq_one n hS
    (keepsPaths_of_homotopicRel ((homotopicRel_of_isotopicThrough
      ((Mod.mk_eq_mk_iff.1 hφ).isotopicThrough.of_le fun _ hk => hk.1.2)).trans h))
  exact Mod.mk_eq_mk_iff.1 (hφ.symm.trans h1 :
    (QuotientGroup.mk ⟨f, hf⟩ : Mod o (∅ : Set S)) = QuotientGroup.mk 1)

/-- Finitely many points do not disconnect a surface with boundary. -/
theorem joinedIn_compl [ConnectedSpace S] [T2Space S] {Q : Set S} (hQ : Q.Finite) {x y : S}
    (hx : x ∉ Q) (hy : y ∉ Q) : JoinedIn Qᶜ x y := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have h1 := Manifold.isPreconnected_diff_finite (I := 𝓡∂ 2) (M := S)
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)) Manifold.isPreconnected_interior
    (fun _ hx => hx) hQ
  have h2 : IsPreconnected Qᶜ := h1.subset_closure (fun _ h => h.2) (by
    rw [sdiff_eq, inter_comm]
    exact (𝓡∂ 2).dense_interior.open_subset_closure_inter hQ.isClosed.isOpen_compl)
  exact (hQ.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨⟨x, hx⟩, h2⟩).joinedIn x hx y
    hy

/-- **Surfaces with boundary and marked points.**  A diffeomorphism is smoothly isotopic to the
identity relative to the boundary and the marked points if it is homotopic to it relative to both
and the homotopy keeps the complement of the marked points. -/
theorem smoothIsotopicThrough_one_of_boundary_of_marked (hS : IsOfType S g (n + 1) 0)
    (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S) {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (G : (ContinuousMap.id S).HomotopyRel (f : C(S, S)) ((𝓡∂ 2).boundary S ∪ P))
    (hG : ∀ t, ∀ x ∉ P, G (t, x) ∉ P) : SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o P) f 1 := by
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  obtain ⟨b, hb⟩ := boundary_nonempty_of_isOfType hS
  have hGfix : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S ∪ P, G (t, x) = x := fun t x hx => G.eq_fst t hx
  refine hP.induction_on_subset
    (motive := fun Q _ => SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o Q) f 1) P ?_ ?_
  · exact smoothIsotopicThrough_one_of_boundary hS ⟨hf.1, image_empty _⟩
      ⟨⟨G.symm.toHomotopy, fun t x hx => G.symm.eq_fst t (.inl hx)⟩⟩
  intro a Q haP hQP haQ ih
  have hQ := hP.subset hQP
  let M : Opens S := ⟨Qᶜ, hQ.isClosed.isOpen_compl⟩
  have hbQ : b ∉ Q := fun h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint b).1 (hPi (hQP h)) hb
  let γ : Path (⟨b, hbQ⟩ : M) ⟨a, haQ⟩ := (joinedIn_compl hQ hbQ haQ).joined_subtype.somePath
  have hGM : ∀ t, ∀ x : M, G (t, x) ∈ M := fun t x hx => by
    by_cases hxP : (x : S) ∈ P
    · exact x.2 (hGfix t x (.inr hxP) ▸ hx)
    · exact hG t x hxP (hQP hx)
  let GM : C(unitInterval × M, M) :=
    ⟨fun q => ⟨G (q.1, q.2), hGM q.1 q.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  exact smoothIsotopicThrough_insert hQ (hQP.trans hPi) rfl ih (x := ⟨a, haQ⟩) (hPi haP)
    (fun q hq => (G.apply_one q).symm.trans (hGfix 1 q (.inr (insert_subset haP hQP hq))))
    fun L hL0 hL1 hLb p hp => track_homotopic_refl γ (K := L) (G := GM) hL0
      (fun y => Subtype.ext (G.apply_zero _))
      (fun y => Subtype.ext ((hL1 y).trans (G.apply_one _).symm))
      (fun t => hLb t _ hb) (fun t => Subtype.ext (hGfix t b (.inl hb)))
      (fun t => Subtype.ext (hGfix t a (.inr haP))) hp

end Boundary

section Closed

/-- A sphere less at most one point is simply connected. -/
theorem isSimplyConnected_compl_of_sphere {S : Type*} [TopologicalSpace S] (hS : IsOfType S 0 0 0)
    {Q : Set S} (hQ : Q.Subsingleton) : IsSimplyConnected Qᶜ := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_sphere
  rcases hQ.eq_empty_or_singleton with rfl | ⟨q, rfl⟩
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    rw [compl_empty]
    exact ((Homeomorph.Set.univ S).trans e).toHomotopyEquiv.simplyConnectedSpace
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 2)) := .ofContractible _
    rw [← e.isSimplyConnected_image, image_compl_eq e.bijective, image_singleton,
      ← stereographic'_source (n := 2)]
    exact ((stereographic' 2 (e q)).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (e q))).trans
        (Homeomorph.Set.univ _))).toHomotopyEquiv.simplyConnectedSpace

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  {o : Manifold.Orientation I S} {P : Set S} {g : ℕ}

/-- A diffeomorphism of a closed surface that is homotopic to the identity is smoothly isotopic to
it. -/
theorem smoothIsotopicThrough_one_of_closed (hS : IsOfType S g 0 0) {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o (∅ : Set S)) (h : (f : C(S, S)).Homotopic (ContinuousMap.id S)) :
    SmoothIsotopicThrough I (diffeoGroup o (∅ : Set S)) f 1 := by
  let Sg : ClosedOriented (standard g) g :=
    ⟨standardOrientation g, isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))⟩
  have := Sg.isOfType.t2Space
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isOfType_punctured o Sg.orientation hS Sg.isOfType
  refine (Mod.mk_eq_mk_iff (f := ⟨f, hf⟩) (g := 1)).1 ((modCongr Φ hΦ).injective ?_)
  rw [modCongr_mk, modCongr_mk, map_one]
  have h1 := (diffeoGroupCongr Φ hΦ ⟨f, hf⟩).2
  refine Mod.mk_eq_mk_iff.2 (Sg.smoothIsotopicThrough_one h1 fun _ =>
    (BordismPresentation.isotopicThrough_one_of_homotopic Sg (diffeoGroup_le_homeoGroup _ h1)
      ?_).of_le le_top)
  have h2 := ((ContinuousMap.Homotopic.refl (Φ.toHomeomorph : C(S, standard g))).comp h).comp
    (ContinuousMap.Homotopic.refl (Φ.toHomeomorph.symm : C(standard g, S)))
  convert h2 using 1
  · exact ContinuousMap.ext fun z => rfl
  · exact ContinuousMap.ext fun z => (Φ.apply_symm_apply z).symm

/-- On a sphere with at most two marked points, diffeomorphisms that fix them and are homotopic to
the identity are isotopic to it. -/
theorem smoothIsotopicThrough_one_of_sphere (hS : IsOfType S 0 0 0) (hP : P.Finite)
    (hP2 : P.ncard ≤ 2) {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P) (hfP : ∀ p ∈ P, f p = p)
    (h : (f : C(S, S)).Homotopic (ContinuousMap.id S)) :
    SmoothIsotopicThrough I (diffeoGroup o P) f 1 := by
  have := hS.t2Space
  have := hS.compactSpace
  refine hP.induction_on_subset
    (motive := fun Q _ => SmoothIsotopicThrough I (diffeoGroup o Q) f 1) P ?_ ?_
  · exact smoothIsotopicThrough_one_of_closed hS ⟨hf.1, image_empty _⟩ h
  intro a Q haP hQP haQ ih
  have hQ := hP.subset hQP
  have := hQ.to_subtype
  let M : Opens S := ⟨Qᶜ, hQ.isClosed.isOpen_compl⟩
  have : SimplyConnectedSpace M := isSimplyConnected_compl_of_sphere hS
    (ncard_le_one_iff_subsingleton.1 (by
      have h1 := ncard_insert_of_notMem haQ hQ
      have h2 := ncard_le_ncard (insert_subset haP hQP) hP
      omega))
  exact smoothIsotopicThrough_insert hQ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (M := M) rfl ih (x := ⟨a, haQ⟩) BoundarylessManifold.isInteriorPoint
    (fun q hq => hfP q (insert_subset haP hQP hq))
    fun _ _ _ _ _ _ => SimplyConnectedSpace.paths_homotopic _ _

/-- **Closed surfaces with marked points.**  A diffeomorphism is smoothly isotopic to the identity
relative to the marked points if it is homotopic to it relative to them and the homotopy keeps their
complement. -/
theorem smoothIsotopicThrough_one_of_closed_of_marked (hS : IsOfType S g 0 0) (hP : P.Finite)
    {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (G : (ContinuousMap.id S).HomotopyRel (f : C(S, S)) P) (hG : ∀ t, ∀ x ∉ P, G (t, x) ∉ P) :
    SmoothIsotopicThrough I (diffeoGroup o P) f 1 := by
  have := hS.t2Space
  have := hS.compactSpace
  have hfP : ∀ p ∈ P, f p = p := fun p hp => (G.fst_eq_snd hp).symm
  rcases P.eq_empty_or_nonempty with rfl | hP0
  · exact smoothIsotopicThrough_one_of_closed hS hf ⟨G.symm.toHomotopy⟩
  have hcard := hP0.ncard_pos hP
  by_cases hgP : 2 < 2 * g + P.ncard
  swap
  · obtain rfl : g = 0 := by omega
    exact smoothIsotopicThrough_one_of_sphere hS hP (by omega) hf hfP ⟨G.symm.toHomotopy⟩
  let M : Opens S := ⟨Pᶜ, hP.isClosed.isOpen_compl⟩
  have hMP : (M : Set S)ᶜ = P := compl_compl P
  let k : M ≃ₜ M := f.subtype (mem_iff_of_mem_diffeoGroup rfl hf)
  have hk : (ContinuousMap.id M).Homotopic (k : C(M, M)) :=
    ⟨⟨⟨fun q => ⟨G (q.1, q.2), hG q.1 q.2 q.2.2⟩, Continuous.subtype_mk (by fun_prop) _⟩,
      fun x => Subtype.ext (G.apply_zero _), fun x => Subtype.ext (G.apply_one _)⟩⟩
  exact smoothIsotopicThrough_one_of_opens (M := M) hP
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x hx => hx)
    (eq_empty_of_forall_notMem fun x hx => x.2 hx) hf hfP (fun _ => rfl)
    ((hS.of_finite_compl M (hMP.symm ▸ hP)).mem_smoothIsotopicToOne_of_homotopic
      (hMP.symm ▸ hgP) (f := ⟨k, subtype_mem_diffeoGroup hf _⟩) hk.symm)

end Closed

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S} {g b : ℕ}

/-- **Smooth isotopies from homotopies.**  A diffeomorphism of a compact surface is smoothly
isotopic to the identity relative to the boundary and finitely many marked points if it is homotopic
to it relative to both and the homotopy keeps the complement of the marked points. -/
theorem smoothIsotopicThrough_one_of_homotopy (hS : IsOfType S g b 0) (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (G : (ContinuousMap.id S).HomotopyRel (f : C(S, S)) ((𝓡∂ 2).boundary S ∪ P))
    (hG : ∀ t, ∀ x ∉ P, G (t, x) ∉ P) : SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o P) f 1 := by
  obtain _ | n := b
  · have : BoundarylessManifold (𝓡∂ 2) S :=
      ModelWithCorners.Boundaryless.of_boundary_eq_empty (by
        rw [← TopManifold.boundary_eq_modelBoundary, hS.topManifold_boundary_eq_empty_iff])
    exact smoothIsotopicThrough_one_of_closed_of_marked hS hP hf
      ⟨G.toHomotopy, fun t x hx => G.eq_fst t (.inr hx)⟩ hG
  · exact smoothIsotopicThrough_one_of_boundary_of_marked hS hP hPi hf G hG

/-- **Smooth isotopies from isotopies.**  A diffeomorphism of a compact surface is smoothly isotopic
to the identity relative to the boundary and finitely many marked points if it is isotopic to it
through homeomorphisms that fix the boundary and preserve the marked points. -/
theorem smoothIsotopicThrough_one_of_isotopic (hS : IsOfType S g b 0) (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (h : Homeomorph.IsotopicThrough
      (Homeomorph.fixing ((𝓡∂ 2).boundary S) ⊓ Homeomorph.preserving P) f 1) :
    SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o P) f 1 := by
  have := hS.t2Space
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h.symm
  have hFP : ∀ t x, F (t, x) ∈ P ↔ x ∈ P := fun t x => by
    obtain ⟨m, hm, hmF⟩ := hF t
    conv_lhs => rw [← hmF, ← (show m '' P = P from hm.2), m.injective.mem_set_image]
  refine smoothIsotopicThrough_one_of_homotopy hS hP hPi hf ⟨⟨F, h0, h1⟩, fun t x hx => ?_⟩
    fun t x hx => mt (hFP t x).1 hx
  rcases hx with hx | hx
  · obtain ⟨m, hm, hmF⟩ := hF t
    exact (hmF x).symm.trans (hm.1 x hx)
  · exact (isPreconnected_univ.constant_of_mapsTo hP.isDiscrete (f := fun s => F (s, x))
      (by fun_prop) (fun s _ => (hFP s x).2 hx) (mem_univ t) (mem_univ 0)).trans (h0 x)

/-- **Paths of diffeomorphisms and mapping classes.**  On a compact surface with finitely many
marked points, diffeomorphisms in one path component of the group `Diff⁺(S)` have one mapping
class. -/
theorem mk_eq_mk_of_joined (hS : IsOfType S g b 0) (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S)
    {f k : diffeoGroup o P} (hfk : Joined (point f) (point k)) :
    (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk k := by
  have := hS.compactSpace
  have := hS.t2Space
  have h := (Homeomorph.IsotopicThrough.refl (inv_mem f.2)).mul (isotopicThrough_of_joined hfk).symm
  rw [inv_mul_cancel] at h
  exact QuotientGroup.eq.2 (smoothIsotopicThrough_one_of_isotopic hS hP hPi (f⁻¹ * k).2
    (h.of_le fun m hm => ⟨hm.1.2, hm.2⟩))

end Checks.MarkedIsotopy
