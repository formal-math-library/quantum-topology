/-
Paths in a piece of a surface off a pointed family of circles which bound discs.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SystemSphere
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PieceModelExists

/-!
# Paths in a piece

Cut along a pointed family and capped by discs, a surface consists of spheres, so a piece off the
family embeds in the sphere with finite complement.  When the circles are mapped to loops which
bound discs off a bad set, and the piece holds only two marks, two paths in it from one mark to
the other therefore have images homotopic rel ends off that set, however they wind in the piece.

## Main results

* `FloerAnalysis.INV.exists_pieceEmbedding`: a piece is a sphere without finitely many points.
* `FloerAnalysis.INV.isAvoidingHomotopic_of_piece`: paths in a piece.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {g k d : ℕ} {w : Fin k → X} {γ : Fin d → Circle → X}

/-- A piece off a pointed family embeds in the sphere with finite complement. -/
theorem exists_pieceEmbedding (hX : Surface.IsOfType X g 0 0) (hd : d + 1 = g + k)
    (hγ : IsPointedFamily w γ) (j : Fin k) :
    ∃ h : connectedComponentIn (⋃ l, range (γ l))ᶜ (w j) →
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding h ∧ (range h)ᶜ.Finite := by
  classical
  have : RiemannSurface X := { }
  obtain ⟨T, D, hconn, hcard⟩ := MOV.exists_closedSurface_diffeomorph X hX
  obtain ⟨b, hb, hbd, -, hcompl⟩ := MOV.exists_bands D hγ.isSmoothEmbedding hγ.disjoint
  obtain ⟨C⟩ := Canon.nonempty_bandCapping b hb hbd
  set Γ : Set X := ⋃ l, range (γ l)
  set P₀ : Set X := connectedComponentIn Γᶜ (w j)
  set fromX : X → C.surface.carrier := C.toFun ∘ D with hfromX
  set toX : C.surface.carrier → X := D.symm ∘ C.invFun with htoX
  set Z : Set C.surface.carrier := range fun k => C.disc k 0
  have hmemW : ∀ {x : X}, x ∈ Γᶜ → D x ∈ Canon.coreCompl b := fun hx =>
    hcompl ▸ mem_image_of_mem D hx
  have hfrom : ∀ x ∈ Γᶜ, toX (fromX x) = x := fun x hx => by
    simp [toX, fromX, C.leftInvOn (hmemW hx)]
  have hto : ∀ y ∈ Zᶜ, fromX (toX y) = y := fun y hy => by
    simp [toX, fromX, C.rightInvOn hy]
  have htoΓ : ∀ y ∈ Zᶜ, toX y ∈ Γᶜ := fun y hy => by
    have h := C.mapsTo_invFun hy
    rw [hcompl] at h
    obtain ⟨x, hx, e⟩ := h
    simpa [toX, ← e] using hx
  have hfromc : ContinuousOn fromX Γᶜ := C.contMDiffOn_toFun.continuousOn.comp
    D.continuous.continuousOn fun x hx => hmemW hx
  have htoc : ContinuousOn toX Zᶜ :=
    D.symm.continuous.comp_continuousOn C.contMDiffOn_invFun.continuousOn
  -- the capped surface consists of spheres
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  have hcomps : Nat.card (ConnectedComponents C.surface.carrier) ≤ k := by
    have hsurj : Surjective fun n : Fin k => ConnectedComponents.mk (fromX (w n)) := by
      intro c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y', hy', hy'Z⟩ := (Canon.dense_compl_finset_surface
        (Finset.univ.image fun k => C.disc k 0)).inter_open_nonempty _
          isOpen_connectedComponent ⟨y, mem_connectedComponent⟩
      have hy'Z : y' ∉ Z := by simpa [Z] using hy'Z
      obtain ⟨n, hn, -⟩ := hγ.component (toX y') (htoΓ y' hy'Z)
      refine ⟨n, ConnectedComponents.coe_eq_coe'.2 ?_⟩
      rw [connectedComponent_eq hy']
      exact (isPreconnected_connectedComponentIn.image fromX
        (hfromc.mono (connectedComponentIn_subset _ _))).subset_connectedComponent
          ⟨_, mem_connectedComponentIn (htoΓ y' hy'Z), hto y' hy'Z⟩ ⟨_, hn, rfl⟩
    simpa using Nat.card_le_card_of_surjective _ hsurj
  have hχ := C.hasEulerChar _ (Canon.ClosedOrientedManifold.hasEulerChar_of_homTwoCard hcard)
  set y₀ := fromX (w j) with hy₀
  have hY₀ := isSurfaceOfType_zero_connectedComponent C.surface hχ (by omega) y₀
  -- the sphere of the piece
  let U : TopologicalSpace.Opens C.surface.carrier :=
    ⟨connectedComponent y₀, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let Y : Canon.ClosedOrientedManifold 2 :=
    { carrier := U, orientation := C.surface.orientation.restrict U }
  obtain ⟨D₂⟩ := Canon.FourPuncturedSphere.exists_diffeomorph_sphere Y.orientation hY₀
  have hmaps : MapsTo fromX P₀ (U : Set C.surface.carrier) := fun x hx =>
    (isPreconnected_connectedComponentIn.image fromX
      (hfromc.mono (connectedComponentIn_subset _ _))).subset_connectedComponent
        ⟨w j, mem_connectedComponentIn (hγ.notMem j), rfl⟩ ⟨x, hx, rfl⟩
  have hnotZ : ∀ x ∈ P₀, fromX x ∉ Z := fun x hx h =>
    C.mapsTo_toFun (hmemW (connectedComponentIn_subset _ _ hx)) h
  let f : P₀ → (Zᶜ : Set C.surface.carrier) := fun x => ⟨fromX x, hnotZ x x.2⟩
  have hf : IsEmbedding f :=
    IsEmbedding.of_comp ((hfromc.mono (connectedComponentIn_subset _ _)).domRestrict.subtype_mk _)
      (continuousOn_iff_continuous_domRestrict.1 htoc) (by
        rw [show Zᶜ.domRestrict toX ∘ f = Subtype.val from
          funext fun x => hfrom x (connectedComponentIn_subset _ _ x.2)]
        exact IsEmbedding.subtypeVal)
  let fY : P₀ → Y.carrier := fun x => ⟨fromX x, hmaps x.2⟩
  have hfY : IsEmbedding fY := IsEmbedding.of_comp
    ((hfromc.mono (connectedComponentIn_subset _ _)).domRestrict.subtype_mk _)
    continuous_subtype_val (IsEmbedding.subtypeVal.comp hf :)
  refine ⟨D₂ ∘ fY, D₂.toHomeomorph.isEmbedding.comp hfY,
    ((finite_range fun k => C.disc k 0).preimage Subtype.val_injective.injOn |>.image D₂).subset
      fun q hq => ?_⟩
  refine ⟨D₂.symm q, ?_, D₂.apply_symm_apply q⟩
  by_contra hZ
  set y : C.surface.carrier := (D₂.symm q : Y.carrier).1
  have hUc : IsPreconnected ((U : Set C.surface.carrier) \ Z) :=
    Manifold.isPreconnected_diff_finite (I := 𝓡 2)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) U.2
      isPreconnected_connectedComponent (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (finite_range _)
  have hsub : toX '' ((U : Set C.surface.carrier) \ Z) ⊆ P₀ :=
    (hUc.image toX (htoc.mono fun z hz => hz.2)).subset_connectedComponentIn
      ⟨y₀, ⟨mem_connectedComponent, hnotZ _ (mem_connectedComponentIn (hγ.notMem j))⟩,
        hfrom _ (hγ.notMem j)⟩
      (image_subset_iff.2 fun z hz => htoΓ z hz.2)
  refine hq ⟨⟨toX y, hsub ⟨y, ⟨(D₂.symm q).2, hZ⟩, rfl⟩⟩, ?_⟩
  refine (congrArg D₂ (Subtype.ext ?_)).trans (D₂.apply_symm_apply q)
  exact hto y hZ

variable {Y : Type*} [TopologicalSpace Y] {e : X → Y}

/-- **Paths in a piece.**  When the circles are mapped to loops which bound discs in `B` and a
piece meets a closed set `K` away from the circles only in the two marks `a` and `b`, outside of
which the surface is mapped into `B`, the images of two paths in the piece from `a` to `b` are
homotopic rel ends off every set which `B` misses. -/
theorem isAvoidingHomotopic_of_piece (hX : Surface.IsOfType X g 0 0) (hd : d + 1 = g + k)
    (hγ : IsPointedFamily w γ) (j : Fin k) {a b : X}
    (ha : a ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (w j))
    (hb : b ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)) (hab : a ≠ b) (he : Continuous e)
    {K : Set X} (hK : IsClosed K) (hKγ : ∀ l, Disjoint (range (γ l)) K)
    (hKpiece : K ∩ connectedComponentIn (⋃ l, range (γ l))ᶜ (w j) ⊆ {a, b}) {B A' bad : Set Y}
    (heB : ∀ y ∉ K, e y ∈ B) (hBA : B ⊆ A') (hBbad : Disjoint B bad) (hea : e a ∈ A')
    (heb : e b ∈ A')
    (hdisc : ∀ l, ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ B ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ l u))
    {σ σ' : ℝ → X} (hσ : ContinuousOn σ (Icc 0 1)) (hσ' : ContinuousOn σ' (Icc 0 1))
    (hσP : ∀ s ∈ Ioo (0 : ℝ) 1,
      σ s ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (w j) \ {a, b})
    (hσP' : ∀ s ∈ Ioo (0 : ℝ) 1,
      σ' s ∈ connectedComponentIn (⋃ l, range (γ l))ᶜ (w j) \ {a, b})
    (h0 : σ 0 = a) (h1 : σ 1 = b) (h0' : σ' 0 = a) (h1' : σ' 1 = b) :
    BP.IsAvoidingHomotopic A' bad (e ∘ σ) (e ∘ σ') := by
  have : RiemannSurface X := { }
  set P₀ := connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)
  obtain ⟨h, hh, hfin⟩ := exists_pieceEmbedding hX hd hγ j
  obtain ⟨f, P, η, -, hP, hf, himg, hPη, -, hball, hclo⟩ :=
    exists_planeCoordinate hh hfin hb ha hab.symm
  have hmc : BP.IsMarkedCoordinate P₀ b a f P :=
    ⟨hP, fun h0 => hPη 0 h0 (by simp), hf, himg, hball, hclo⟩
  have hcl : closure P₀ ⊆ P₀ ∪ ⋃ l, range (γ l) := fun y hy =>
    or_iff_not_imp_right.2 fun hyΓ => by
      have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
      have hopen : IsOpen (connectedComponentIn (⋃ l, range (γ l))ᶜ y) :=
        ((isClosed_iUnion_of_finite fun l =>
          (isCompact_range (hγ.isSmoothEmbedding l).contMDiff.continuous).isClosed)
          |>.isOpen_compl).connectedComponentIn
      obtain ⟨z, hz, hzP⟩ := mem_closure_iff.1 hy _ hopen (mem_connectedComponentIn hyΓ)
      rw [show P₀ = _ from connectedComponentIn_eq hzP, ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hyΓ
  refine BP.isAvoidingHomotopic_of_cappedSphere hmc he (fun y hy => heB y fun hyK => hy.2 ?_)
    (BP.hasCaps_of_discs hγ.isSmoothEmbedding hγ.disjoint hcl hmc he hK hKγ heB hdisc) hBA hBbad
    heb hea hσ hσ' (fun s hs => by rw [pair_comm]; exact hσP s hs)
    (fun s hs => by rw [pair_comm]; exact hσP' s hs) h0 h1 h0' h1' hb ha
  rw [pair_comm]
  exact hKpiece ⟨hyK, hy.1⟩

end FloerAnalysis.INV

end
