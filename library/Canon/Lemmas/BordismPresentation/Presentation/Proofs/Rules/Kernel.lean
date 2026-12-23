/-
Maps of the incoming end which extend over an ascending bordism act through tracks.
-/
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Extension
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Homotopic
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential

/-!
# The kernel on the incoming side

Let `f` be a map of the incoming end of an ascending bordism which a map of the bordism extends
that fixes the outgoing end.  Then `f` moves the loops of each component, retracted to that
component, only along a track.  The same holds in the middle of two ascending bordisms glued
along their incoming ends.  Such a diffeomorphism is homotopic to the identity on the components
which it keeps, by the theorem of Dehn, Nielsen and Baer, and those which it moves are spheres.
A circle of the outgoing end is carried by an ascending bordism to one circle at most, up to
null-homotopic ones.

## Main definitions

* `BordismPresentation.ActsThroughTracks f`: the action on loops.

## Main results

* `BordismPresentation.Handle.IsAscending.sameCircle_or_nullhomotopic`: injectivity.
* `BordismPresentation.actsThroughTracks_of_comp_eq`,
  `BordismPresentation.actsThroughTracks_of_middle`: the kernels.
* `BordismPresentation.ActsThroughTracks.homotopic_id`,
  `BordismPresentation.ActsThroughTracks.exists_homotopy_component`,
  `BordismPresentation.ActsThroughTracks.isOfType_zero`: what this says.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Topology CategoryTheory BordismB
open Manifold (halfLineMk halfLineCoord)
open BordismPresentation.Surgery

noncomputable section

namespace BordismPresentation

variable {L M N : ClosedOrientedManifold 2}

/-- The map `f` acts on the loops of each component, retracted to that component, through a
track. -/
def ActsThroughTracks (f : C(L.carrier, L.carrier)) : Prop :=
  ∀ x₀ : L.carrier, ∃ ρ : C(L.carrier, L.carrier), (∀ y ∈ pathComponent x₀, ρ y = y) ∧
    (∀ y ∉ pathComponent x₀, ρ y = x₀) ∧ ∃ q : Path x₀ (ρ (f x₀)), ∀ γ : Path x₀ x₀,
      (γ.map (ρ.comp f).continuous).Homotopic (q.symm.trans (γ.trans q))

/-- A surface retracts to each of its components. -/
theorem exists_componentRetraction (L : ClosedOrientedManifold 2) (x₀ : L.carrier) :
    ∃ u : C(L.carrier, pathComponent x₀), (∀ y : pathComponent x₀, u y = y) ∧
      ∀ y ∉ pathComponent x₀, (u y : L.carrier) = x₀ := by
  classical
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  let ρ : L.carrier → pathComponent x₀ := fun y =>
    if h : y ∈ pathComponent x₀ then ⟨y, h⟩ else ⟨x₀, mem_pathComponent_self x₀⟩
  have hρU : ∀ y : pathComponent x₀, ρ y = y := fun y => dif_pos y.2
  have hρ : Continuous ρ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases h : y ∈ pathComponent x₀
    · refine ((IsOpen.pathComponent x₀).isOpenEmbedding_subtypeVal.continuousAt_iff
        (x := ⟨y, h⟩)).1 ?_
      exact (continuous_id.congr fun z : pathComponent x₀ => (hρU z).symm).continuousAt
    · exact (continuousAt_const (y := (⟨x₀, mem_pathComponent_self x₀⟩ : pathComponent x₀))).congr
        (Filter.eventually_of_mem ((IsClosed.pathComponent x₀).isOpen_compl.mem_nhds h)
          fun z hz => (show ρ z = ⟨x₀, _⟩ from dif_neg hz).symm)
  exact ⟨⟨ρ, hρ⟩, hρU, fun y hy => congrArg Subtype.val (dif_neg hy)⟩

/-- A path component is path connected as a space. -/
theorem pathConnectedSpace_pathComponent (x₀ : L.carrier) :
    PathConnectedSpace (pathComponent x₀) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent

namespace Handle.IsAscending

variable {W : BordismB L M} (hW : IsAscending W)
include hW

/-- An ascending bordism retracts to each component of its incoming end. -/
theorem exists_retraction (x₀ : L.carrier) :
    ∃ r : C(W.carrier, L.carrier), (∀ y ∈ pathComponent x₀, r (W.inEnd y) = y) ∧
      ∀ y ∉ pathComponent x₀, r (W.inEnd y) = x₀ := by
  have := pathConnectedSpace_pathComponent x₀
  obtain ⟨u, hu, hu'⟩ := exists_componentRetraction L x₀
  obtain ⟨U, hU⟩ := hW.exists_extension _ u
  exact ⟨⟨fun w => (U w : L.carrier), continuous_subtype_val.comp U.continuous⟩,
    fun y hy => congrArg Subtype.val ((DFunLike.congr_fun hU y).trans (hu ⟨y, hy⟩)),
    fun y hy => (congrArg Subtype.val (DFunLike.congr_fun hU y)).trans (hu' y hy)⟩

/-- Two maps which agree on the outgoing end act alike, up to a track, on the loops of the
incoming end. -/
theorem exists_conj {T : Type*} [TopologicalSpace T] (Φ Φ' : C(W.carrier, T))
    (he : ∀ y, Φ (W.outEnd y) = Φ' (W.outEnd y)) (x : L.carrier) :
    ∃ q : Path (Φ' (W.inEnd x)) (Φ (W.inEnd x)), ∀ γ : Path x x,
      (γ.map (Φ.comp W.inEnd).continuous).Homotopic
        (q.symm.trans ((γ.map (Φ'.comp W.inEnd).continuous).trans q)) := by
  obtain ⟨y, p, hp⟩ := hW.exists_lift x
  let A : Path (Φ (W.inEnd x)) (Φ' (W.outEnd y)) := (p.map Φ.continuous).cast rfl (he y).symm
  let B : Path (Φ' (W.inEnd x)) (Φ' (W.outEnd y)) := p.map Φ'.continuous
  refine ⟨B.trans A.symm, fun γ => ?_⟩
  obtain ⟨δ, hδ⟩ := hp γ
  let D : Path (Φ' (W.outEnd y)) (Φ' (W.outEnd y)) := (δ.map W.outEnd.continuous).map Φ'.continuous
  have h₁ : (γ.map (Φ.comp W.inEnd).continuous).Homotopic (A.trans (D.trans A.symm)) := by
    rw [show D = ((δ.map W.outEnd.continuous).map Φ.continuous).cast (he y).symm (he y).symm from
      Path.ext (funext fun t => (he (δ t)).symm)]
    refine (hδ.map Φ).trans ?_
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact Path.Homotopic.refl _
  have h₂ : (γ.map (Φ'.comp W.inEnd).continuous).Homotopic (B.trans (D.trans B.symm)) := by
    refine (hδ.map Φ').trans ?_
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  refine Path.Homotopic.Quotient.eq.1 ?_
  have G₁ := Path.Homotopic.Quotient.eq.2 h₁
  have G₂ := Path.Homotopic.Quotient.eq.2 h₂
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at G₁ G₂ ⊢
  rw [G₁, G₂]
  simp [Path.Homotopic.Quotient.trans_assoc]
  simp [← Path.Homotopic.Quotient.trans_assoc]

/-- **The kernel of a map.**  A map which a map of an ascending bordism extends that fixes the
outgoing end acts through tracks. -/
theorem actsThroughTracks (ψ : C(W.carrier, W.carrier)) (f : C(L.carrier, L.carrier))
    (hout : ∀ y, ψ (W.outEnd y) = W.outEnd y) (hin : ∀ x, ψ (W.inEnd x) = W.inEnd (f x)) :
    ActsThroughTracks f := by
  intro x₀
  obtain ⟨r, hr, hr'⟩ := hW.exists_retraction x₀
  refine ⟨r.comp W.inEnd, hr, hr', ?_⟩
  obtain ⟨q, hq⟩ := hW.exists_conj (r.comp ψ) r (fun y => congrArg r (hout y)) x₀
  have e₀ : x₀ = r (W.inEnd x₀) := (hr _ (mem_pathComponent_self x₀)).symm
  have e₁ : (r.comp W.inEnd) (f x₀) = (r.comp ψ) (W.inEnd x₀) := congrArg r (hin x₀).symm
  refine ⟨q.cast e₀ e₁, fun γ => ?_⟩
  have hγ : ∀ t, r (W.inEnd (γ t)) = γ t := fun t => hr _ ⟨(γ.subpath 0 t).cast γ.source.symm rfl⟩
  have h := (hq γ).pathCast e₁ e₁
  rw [show (γ.map ((r.comp W.inEnd).comp f).continuous) =
    (γ.map ((r.comp ψ).comp W.inEnd).continuous).cast e₁ e₁ from
      Path.ext (funext fun t => congrArg r (hin (γ t)).symm)]
  refine h.trans ?_
  rw [show γ.map (r.comp W.inEnd).continuous = γ.cast e₀.symm e₀.symm from
    Path.ext (funext fun t => hγ t)]
  exact Path.Homotopic.refl _

/-- **Injectivity.**  Circles of the incoming end which an ascending bordism carries to one circle
of the outgoing end are the same or are both null-homotopic. -/
theorem sameCircle_or_nullhomotopic {a a' : C(Circle, L.carrier)}
    (h : SameCircle (W.inEnd.comp a) (W.inEnd.comp a')) :
    SameCircle a a' ∨ (a.Nullhomotopic ∧ a'.Nullhomotopic) := by
  have : PreconnectedSpace Circle := inferInstance
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  have hmem : ∀ (b : C(Circle, L.carrier)) u, b u ∈ pathComponent (b 1) := fun b u => by
    rw [pathComponent_eq_connectedComponent]
    exact (isPreconnected_range b.continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨u, rfl⟩
  by_cases hc : a' 1 ∈ pathComponent (a 1)
  · obtain ⟨r, hr, -⟩ := hW.exists_retraction (a 1)
    have e : ∀ b : C(Circle, L.carrier), (∀ u, b u ∈ pathComponent (a 1)) →
        r.comp (W.inEnd.comp b) = b := fun b hb => ContinuousMap.ext fun u => hr _ (hb u)
    have h' := h.map r
    rw [e a (hmem a), e a' fun u => pathComponent_congr hc ▸ hmem a' u] at h'
    exact .inl h'
  refine .inr ⟨?_, ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hW.exists_retraction (a 1)
    have h' := h.map r
    rw [show r.comp (W.inEnd.comp a) = a from ContinuousMap.ext fun u => hr _ (hmem a u),
      show r.comp (W.inEnd.comp a') = ContinuousMap.const _ (a 1) from
        ContinuousMap.ext fun u => hr' _ fun hu => hc (pathComponent_congr hu ▸
          (pathComponent_congr (hmem a' u)).symm ▸ mem_pathComponent_self (a' 1))] at h'
    exact ⟨a 1, h'.elim id id⟩
  · obtain ⟨r, hr, hr'⟩ := hW.exists_retraction (a' 1)
    have h' := h.symm.map r
    rw [show r.comp (W.inEnd.comp a') = a' from ContinuousMap.ext fun u => hr _ (hmem a' u),
      show r.comp (W.inEnd.comp a) = ContinuousMap.const _ (a' 1) from
        ContinuousMap.ext fun u => hr' _ fun hu => hc (pathComponent_congr (hmem a u) ▸
          (pathComponent_congr hu).symm ▸ mem_pathComponent_self (a' 1))] at h'
    exact ⟨a' 1, h'.elim id id⟩

end Handle.IsAscending

/-- Circles carried to one circle by a class which ascends are the same or both null. -/
theorem Surgery.sameCircle_or_nullhomotopic_of_carried {x : L ⟶ M}
    (hx : ∀ W, x = Hom.mk W → Handle.IsAscending W) {a a' : C(Circle, L.carrier)}
    {b : C(Circle, M.carrier)} (h : Carried x (some a) (some b))
    (h' : Carried x (some a') (some b)) :
    SameCircle a a' ∨ (a.Nullhomotopic ∧ a'.Nullhomotopic) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  obtain ⟨W, hW, hab⟩ := h
  obtain ⟨W', hW', hab'⟩ := h'
  obtain ⟨ψ, hin, hout⟩ :=
    BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 (hW'.symm.trans hW))
  have hab'' := hab'.map ⟨ψ, ψ.continuous⟩
  rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc,
    show (⟨ψ, ψ.continuous⟩ : C(W'.carrier, W.carrier)).comp W'.inEnd = W.inEnd from
      ContinuousMap.ext hin,
    show (⟨ψ, ψ.continuous⟩ : C(W'.carrier, W.carrier)).comp W'.outEnd = W.outEnd from
      ContinuousMap.ext hout] at hab''
  exact (hx W hW).sameCircle_or_nullhomotopic (hab.trans hab''.symm)

/-- **The kernel on the incoming side.** -/
theorem actsThroughTracks_of_comp_eq {W : BordismB L M} (hW : Handle.IsAscending W)
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier} {hf : L.orientation.Preserves L.orientation f}
    (h : CategoryStruct.comp (X := L) (Y := L) (Z := M) (Hom.ofDiffeo f hf) (Hom.mk W) =
      Hom.mk W) : ActsThroughTracks (f.toHomeomorph : C(L.carrier, L.carrier)) := by
  obtain ⟨ψ, hin, hout⟩ := BordismB.Equiv.exists_homeomorph
    (Hom.mk_eq_mk_iff.1 ((Hom.ofDiffeo_comp_mk W f hf).symm.trans h).symm)
  exact hW.actsThroughTracks ⟨ψ, ψ.continuous⟩ _ hout hin

/-- **The kernel in the middle.**  A diffeomorphism inserted between a reversed ascending bordism
and an ascending one without changing the class acts through tracks. -/
theorem actsThroughTracks_of_middle {W₁ : BordismB M L} {W₂ : BordismB M N}
    (h₁ : Handle.IsAscending W₁) (h₂ : Handle.IsAscending W₂)
    {f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier} {hf : M.orientation.Preserves M.orientation f}
    (h : CategoryStruct.comp (X := L) (Y := M) (Z := N) (Hom.mk W₁.reverse)
        (CategoryStruct.comp (X := M) (Y := M) (Z := N) (Hom.ofDiffeo f hf) (Hom.mk W₂)) =
      CategoryStruct.comp (X := L) (Y := M) (Z := N) (Hom.mk W₁.reverse) (Hom.mk W₂)) :
    ActsThroughTracks (f.toHomeomorph : C(M.carrier, M.carrier)) := by
  let X := glue W₁.reverse W₂
  let X' := glue W₁.reverse (W₂.relabelIn f hf)
  have hX := isGluing_glue W₁.reverse W₂
  have hX' := isGluing_glue W₁.reverse (W₂.relabelIn f hf)
  have e : Hom.mk X' = Hom.mk X :=
    ((Hom.mk_comp_mk W₁.reverse (W₂.relabelIn f hf)).symm.trans
      (congrArg (Hom.comp (Hom.mk W₁.reverse)) (Hom.ofDiffeo_comp_mk W₂ f hf).symm)).trans
      (h.trans (Hom.mk_comp_mk W₁.reverse W₂))
  obtain ⟨Ψ, hin, hout⟩ := BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 e)
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  intro x₀
  have := pathConnectedSpace_pathComponent x₀
  obtain ⟨u, hu, hu'⟩ := exists_componentRetraction M x₀
  obtain ⟨U₁, hU₁⟩ := h₁.exists_extension _ u
  obtain ⟨U₂, hU₂⟩ := h₂.exists_extension _ u
  let v : C(pathComponent x₀, M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨R, hR₁, hR₂⟩ := Handle.exists_glue_map hX (v.comp U₁) (v.comp U₂)
    (ContinuousMap.ext fun y => congrArg v
      ((DFunLike.congr_fun hU₁ y).trans (DFunLike.congr_fun hU₂ y).symm))
  let ρ : C(M.carrier, M.carrier) := v.comp u
  refine ⟨ρ, fun y hy => congrArg Subtype.val (hu ⟨y, hy⟩), hu', ?_⟩
  -- from each side the loops of the middle are those of an end, which is fixed
  let j₁ := W₁.reverse.glueInl (W₂.relabelIn f hf)
  let j₂ := W₁.reverse.glueInr (W₂.relabelIn f hf)
  let Φ₁ : C(W₁.carrier, M.carrier) :=
    R.comp ⟨fun w => Ψ (j₁ w), Ψ.continuous.comp hX'.continuous_left⟩
  let Φ₂ : C(W₂.carrier, M.carrier) :=
    R.comp ⟨fun w => Ψ (j₂ w), Ψ.continuous.comp hX'.continuous_right⟩
  have e₁ : ∀ y, Φ₁ (W₁.outEnd y) = (v.comp U₁) (W₁.outEnd y) := fun y => by
    obtain ⟨ε, hε, hj⟩ := hX'.exists_inCollar
    obtain ⟨ε', hε', hj'⟩ := hX.exists_inCollar
    show R (Ψ (W₁.reverse.glueInl (W₂.relabelIn f hf)
      (W₁.reverse.inCollar (halfLineMk 0, y)))) = _
    rw [hj _ (h0.trans_lt hε)]
    exact (congrArg R (hin y)).trans
      ((congrArg R (hj' (halfLineMk 0, y) (h0.trans_lt hε')).symm).trans (hR₁ _))
  have e₂ : ∀ z, Φ₂ (W₂.outEnd z) = (v.comp U₂) (W₂.outEnd z) := fun z => by
    obtain ⟨ε, hε, hj⟩ := hX'.exists_outCollar
    obtain ⟨ε', hε', hj'⟩ := hX.exists_outCollar
    show R (Ψ (W₁.reverse.glueInr (W₂.relabelIn f hf)
      ((W₂.relabelIn f hf).outCollar (halfLineMk 0, z)))) = _
    rw [hj _ (h0.trans_lt hε)]
    exact (congrArg R (hout z)).trans
      ((congrArg R (hj' (halfLineMk 0, z) (h0.trans_lt hε')).symm).trans (hR₂ _))
  obtain ⟨q₁, hq₁⟩ := h₁.exists_conj Φ₁ (v.comp U₁) e₁ x₀
  obtain ⟨q₂, hq₂⟩ := h₂.exists_conj Φ₂ (v.comp U₂) e₂ (f x₀)
  have hseam : ∀ y, Φ₂ (W₂.inEnd (f y)) = Φ₁ (W₁.inEnd y) := fun y =>
    congrArg (fun w => R (Ψ w)) ((hX'.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
  have hU₁' : ∀ y, (v.comp U₁) (W₁.inEnd y) = ρ y := fun y =>
    congrArg Subtype.val (DFunLike.congr_fun hU₁ y)
  have hU₂' : ∀ y, (v.comp U₂) (W₂.inEnd y) = ρ y := fun y =>
    congrArg Subtype.val (DFunLike.congr_fun hU₂ y)
  have hρ₀ : x₀ = ρ x₀ := (congrArg Subtype.val (hu ⟨x₀, mem_pathComponent_self x₀⟩)).symm
  let a : Path x₀ (Φ₁ (W₁.inEnd x₀)) := q₁.cast (hρ₀.trans (hU₁' x₀).symm) rfl
  let b : Path (ρ (f x₀)) (Φ₁ (W₁.inEnd x₀)) := q₂.cast (hU₂' (f x₀)).symm (hseam x₀).symm
  refine ⟨a.trans b.symm, fun γ => ?_⟩
  let S : Path (Φ₁ (W₁.inEnd x₀)) (Φ₁ (W₁.inEnd x₀)) := γ.map (Φ₁.comp W₁.inEnd).continuous
  let Γ : Path (ρ (f x₀)) (ρ (f x₀)) :=
    γ.map (ρ.comp (f.toHomeomorph : C(M.carrier, M.carrier))).continuous
  have H₁ : S.Homotopic (a.symm.trans (γ.trans a)) := by
    refine (hq₁ γ).trans ?_
    rw [show γ.map ((v.comp U₁).comp W₁.inEnd).continuous =
      γ.cast (hρ₀.trans (hU₁' x₀).symm).symm (hρ₀.trans (hU₁' x₀).symm).symm from
        Path.ext (funext fun t => (hU₁' (γ t)).trans (congrArg Subtype.val
          (hu ⟨γ t, ⟨(γ.subpath 0 t).cast γ.source.symm rfl⟩⟩)))]
    exact Path.Homotopic.refl _
  have H₂ : S.Homotopic (b.symm.trans (Γ.trans b)) := by
    rw [show S = ((γ.map f.continuous).map (Φ₂.comp W₂.inEnd).continuous).cast (hseam x₀).symm
      (hseam x₀).symm from Path.ext (funext fun t => (hseam (γ t)).symm)]
    refine ((hq₂ (γ.map f.continuous)).pathCast (hseam x₀).symm (hseam x₀).symm).trans ?_
    rw [show (γ.map f.continuous).map ((v.comp U₂).comp W₂.inEnd).continuous =
      Γ.cast (hU₂' (f x₀)) (hU₂' (f x₀)) from Path.ext (funext fun t => hU₂' (f (γ t)))]
    exact Path.Homotopic.refl _
  refine Path.Homotopic.Quotient.eq.1 ?_
  show Path.Homotopic.Quotient.mk Γ = _
  erw [Path.trans_symm a b.symm, Path.symm_symm]
  have G₁ := Path.Homotopic.Quotient.eq.2 H₁
  have G₂ := Path.Homotopic.Quotient.eq.2 H₂
  simp only [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at G₁ G₂ ⊢
  have key := congrArg (fun z => (Path.Homotopic.Quotient.mk b).trans
    (z.trans (Path.Homotopic.Quotient.mk b).symm)) (G₂.symm.trans G₁)
  simp [Path.Homotopic.Quotient.trans_assoc] at key
  rw [← Path.Homotopic.Quotient.trans_assoc] at key
  simp at key
  simpa [Path.Homotopic.Quotient.trans_assoc] using key

/-- A component in which all loops at one point are null is a sphere. -/
theorem isOfType_zero_of_loops {x : L.carrier}
    (hloops : ∀ γ : Path x x, γ.Homotopic (Path.refl x)) :
    Surface.IsOfType (connectedComponent x) 0 0 0 := by
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  obtain ⟨n, hn⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent L.orientation x
  obtain rfl : n = 0 := by
    by_contra h0
    obtain ⟨e⟩ :=
      Goldman.nonempty_fundamentalGroup_mulOpposite_mulEquiv hn ⟨x, mem_connectedComponent⟩
    have hpc : pathComponent x = connectedComponent x := pathComponent_eq_connectedComponent x
    obtain ⟨u, hu, -⟩ := exists_componentRetraction L x
    let r : C(L.carrier, connectedComponent x) :=
      ⟨fun y => ⟨(u y : L.carrier), (Set.ext_iff.1 hpc _).1 (u y).2⟩,
      (continuous_subtype_val.comp u.continuous).subtype_mk _⟩
    have hr : ∀ y : connectedComponent x, r y.1 = y := fun y =>
      Subtype.ext (congrArg Subtype.val (hu ⟨y.1, hpc.symm ▸ y.2⟩) :)
    have : Subsingleton
        (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩) := by
      refine subsingleton_of_forall_eq 1 fun a => ?_
      induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
      have h := ((hloops (γ.map continuous_subtype_val)).map r).pathCast
        (hr ⟨x, mem_connectedComponent⟩).symm (hr ⟨x, mem_connectedComponent⟩).symm
      rw [show ((γ.map continuous_subtype_val).map r.continuous).cast
        (hr ⟨x, mem_connectedComponent⟩).symm (hr ⟨x, mem_connectedComponent⟩).symm = γ from
          Path.ext (funext fun t => hr (γ t))] at h
      exact (Path.Homotopic.Quotient.eq.2 h).trans (Path.Homotopic.Quotient.eq.2
        (by rw [show ((Path.refl x).map r.continuous).cast (hr ⟨x, mem_connectedComponent⟩).symm
          (hr ⟨x, mem_connectedComponent⟩).symm = Path.refl _ from
            Path.ext (funext fun t => hr ⟨x, mem_connectedComponent⟩)]))
    have hS : Subsingleton (SurfaceGroup n) := e.symm.toEquiv.subsingleton
    let φ : Fin n ⊕ Fin n → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
    have hφ : ∀ r ∈ ({SurfaceGroup.relator n} : Set (FreeGroup (Fin n ⊕ Fin n))),
        FreeGroup.lift φ r = 1 := by
      rintro _ rfl
      rw [← Goldman.surfaceRelator_eq_relator, Surface.surfaceRelator, map_list_prod]
      refine List.prod_eq_one fun z hz => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
      simp [φ]
    have h := congrArg (PresentedGroup.toGroup hφ)
      (Subsingleton.elim (PresentedGroup.of (Sum.inl ⟨0, Nat.pos_of_ne_zero h0⟩) :
        SurfaceGroup n) 1)
    rw [map_one] at h
    simp [φ] at h
  exact hn

namespace ActsThroughTracks

variable {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier}

/-- A component which is kept has a homotopy from the diffeomorphism to the identity. -/
theorem exists_homotopy_component
    (hf' : ActsThroughTracks (f.toHomeomorph : C(L.carrier, L.carrier)))
    (hf : L.orientation.Preserves L.orientation f) {x : L.carrier}
    (hx : f x ∈ connectedComponent x) :
    ∃ K : C(I × L.carrier, L.carrier),
      ∀ y ∈ connectedComponent x, K (0, y) = f y ∧ K (1, y) = y := by
  classical
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  have hkeep : ∀ y ∈ connectedComponent x, f y ∈ connectedComponent x := fun y hy => by
    have e := f.toHomeomorph.continuous.image_connectedComponent_subset x (mem_image_of_mem _ hy)
    show f y ∈ connectedComponent x
    rw [connectedComponent_eq hx]
    exact e
  let U : TopologicalSpace.Opens L.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set L.carrier) := isClosed_connectedComponent
  have hmem : ∀ y, y ∈ U ↔ f y ∈ U := fun y => ⟨hkeep y, fun hy => by
    have hy' : f y ∈ connectedComponent (f x) := connectedComponent_eq hx ▸ hy
    have e := f.symm.toHomeomorph.continuous.image_connectedComponent_subset (f x)
      (mem_image_of_mem _ hy')
    show y ∈ connectedComponent x
    simpa using e⟩
  -- the surface of the component and the restricted diffeomorphism
  let C := L.restrictOpens U hU
  let fC : C.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ C.carrier :=
    { toEquiv := f.toEquiv.subtypeEquiv hmem
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).1
        (f.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).1
        (f.symm.contMDiff.comp contMDiff_subtype_val) }
  have hfC : C.orientation.Preserves C.orientation fC := by
    have h1 : C.orientation.Preserves L.orientation (Subtype.val ∘ fC) :=
      hf.comp (g := (Subtype.val : U → L.carrier))
        (L.orientation.restrictOpens_preserves U) (f.mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
    exact fun y => Manifold.Orientation.PreservesAt.of_comp_left
      (L.orientation.restrictOpens_preserves U (fC y)) (h1 y)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (fC.mdifferentiable (by simp) y)
  obtain ⟨n, hn⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent L.orientation x
  let Sg : Surface.ClosedOriented C.carrier n := ⟨C.orientation, hn⟩
  obtain ⟨u, hu, -⟩ := exists_componentRetraction L x
  have hpc : pathComponent x = connectedComponent x := pathComponent_eq_connectedComponent x
  let r : C(L.carrier, C.carrier) :=
    ⟨fun y => ⟨(u y : L.carrier), show (u y : L.carrier) ∈ connectedComponent x from
      (Set.ext_iff.1 hpc _).1 (u y).2⟩,
    (continuous_subtype_val.comp u.continuous).subtype_mk _⟩
  have hr : ∀ y : C.carrier, r y.1 = y := fun y =>
    Subtype.ext (congrArg Subtype.val (hu ⟨y.1, hpc.symm ▸ y.2⟩) :)
  have hiso : (fC.toHomeomorph : C(C.carrier, C.carrier)).Homotopic (ContinuousMap.id _) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · exact (Sg.isotopicThrough_one_of_genus_zero
        (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt (h := fC.toHomeomorph)
          (fun x _ => fC.mdifferentiable (by simp) x) fun x _ => hfC x)).homotopic
    obtain ⟨ρ, hρ, -, q₀, hq₀⟩ := hf' x
    let a : C.carrier := ⟨x, mem_connectedComponent⟩
    have hρf : ρ (f x) = f x := hρ _ (hpc.symm ▸ hx)
    let qC : Path a (fC a) :=
      (q₀.map r.continuous).cast (hr a).symm ((congrArg r hρf).trans (hr (fC a))).symm
    refine (Sg.isOfType.isotopicThrough_one_of_conj hn' fC.toHomeomorph qC.symm 1
      fun b => ?_).homotopic
    induction b using Path.Homotopic.Quotient.ind with | mk γ => ?_
    simp only [map_one, MulAut.one_apply]
    let γL : Path x x := γ.map continuous_subtype_val
    have ee : fC a = r (ρ (f x)) := ((congrArg r hρf).trans (hr (fC a))).symm
    have h := ((hq₀ γL).map r).pathCast ee ee
    have e₁ : ((γL.map (ρ.comp (f.toHomeomorph : C(L.carrier, L.carrier))).continuous).map
        r.continuous).cast ee ee = γ.map fC.continuous :=
      Path.ext (funext fun t => (congrArg r (hρ _ (hpc.symm ▸ hkeep _ (γ t).2))).trans
        (hr (fC (γ t))))
    have e₂ : ((q₀.symm.trans (γL.trans q₀)).map r.continuous).cast ee ee =
        qC.symm.trans (γ.trans qC) := by
      ext1
      funext t
      show r ((q₀.symm.trans (γL.trans q₀)) t) = _
      simp only [Path.trans_apply]
      split_ifs <;> first | rfl | exact hr _
    rw [e₁, e₂] at h
    have h' := Path.Homotopic.Quotient.eq.2 h
    show (Path.Homotopic.Quotient.mk qC.symm.symm).trans
        ((Path.Homotopic.Quotient.mk (γ.map fC.continuous)).trans
          (Path.Homotopic.Quotient.mk qC.symm)) = Path.Homotopic.Quotient.mk γ
    rw [h', Path.symm_symm]
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨H⟩ := hiso
  refine ⟨⟨fun p => (H (p.1, r p.2)).1, continuous_subtype_val.comp (H.continuous.comp
    (continuous_fst.prodMk (r.continuous.comp continuous_snd)))⟩, fun y hy => ?_⟩
  have hy' : r y = ⟨y, hy⟩ := hr ⟨y, hy⟩
  exact ⟨by show (H (0, r y)).1 = f y; rw [H.apply_zero, hy']; rfl,
    by show (H (1, r y)).1 = y; rw [H.apply_one, hy']; rfl⟩

/-- **The kernel is trivial on kept components.**  An orientation-preserving diffeomorphism which
acts through tracks and keeps every component is homotopic to the identity. -/
theorem homotopic_id (hf' : ActsThroughTracks (f.toHomeomorph : C(L.carrier, L.carrier)))
    (hf : L.orientation.Preserves L.orientation f) (hkeep : ∀ x, f x ∈ connectedComponent x) :
    (f.toHomeomorph : C(L.carrier, L.carrier)).Homotopic (ContinuousMap.id L.carrier) := by
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  choose K hK using fun x => hf'.exists_homotopy_component hf (hkeep x)
  let rep : L.carrier → L.carrier := fun y => (ConnectedComponents.mk y).out
  have hrep : ∀ y, y ∈ connectedComponent (rep y) := fun y =>
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq (ConnectedComponents.mk y)).symm
  have hloc : ∀ y, ∀ z ∈ connectedComponent y, rep z = rep y := fun y z hz =>
    congrArg Quotient.out (ConnectedComponents.coe_eq_coe'.2 hz)
  refine ⟨{ toFun := fun p => K (rep p.2) p
            continuous_toFun := continuous_iff_continuousAt.2 fun p =>
              ((K (rep p.2)).continuous.continuousAt).congr
                (Filter.mem_of_superset
                  ((isOpen_connectedComponent.preimage continuous_snd).mem_nhds
                    (show p.2 ∈ connectedComponent p.2 from mem_connectedComponent))
                    fun r hr => (congrArg (fun c => K c r) (hloc p.2 r.2 hr)).symm)
            map_zero_left := fun y => (hK (rep y) y (hrep y)).1
            map_one_left := fun y => (hK (rep y) y (hrep y)).2 }⟩

/-- The loops of a component which is moved are null. -/
theorem homotopic_refl {f : C(L.carrier, L.carrier)} (hf' : ActsThroughTracks f) {x₀ : L.carrier}
    (hx : f x₀ ∉ pathComponent x₀) (γ : Path x₀ x₀) : γ.Homotopic (Path.refl x₀) := by
  obtain ⟨ρ, -, hρ, q, hq⟩ := hf' x₀
  have hC : ∀ s, f (γ s) ∉ pathComponent x₀ := fun s h =>
    hx ((show Joined x₀ (f (γ s)) from h).trans
      ⟨(((γ.map f.continuous).subpath 0 s).cast (by simp) (by simp)).symm⟩)
  have e : x₀ = ρ (f x₀) := (hρ _ hx).symm
  have e' : (γ.map (ρ.comp f).continuous).cast e e = Path.refl x₀ :=
    Path.ext (funext fun s => hρ _ (hC s))
  have key := Path.Homotopic.Quotient.eq.2 ((hq γ).pathCast e e)
  rw [e'] at key
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h' := congrArg (fun a => ((Path.Homotopic.Quotient.mk (q.cast rfl e)).trans a).trans
    (Path.Homotopic.Quotient.mk (q.cast rfl e).symm)) key
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc] at h'
  rw [← Path.Homotopic.Quotient.trans_assoc] at h'
  simpa using h'.symm

/-- **A component which is moved is a sphere.** -/
theorem isOfType_zero {f : C(L.carrier, L.carrier)} (hf' : ActsThroughTracks f) {x : L.carrier}
    (hx : f x ∉ connectedComponent x) : Surface.IsOfType (connectedComponent x) 0 0 0 := by
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  exact isOfType_zero_of_loops
    (hf'.homotopic_refl (by rwa [pathComponent_eq_connectedComponent]))

end ActsThroughTracks

end BordismPresentation
