/-
A free manifold glued to a family of pieces along its ends.
-/
import Canon.Lemmas.CassonGordon.Model.EndFamily
import Canon.Lemmas.CassonGordon.Signature.FreeCover
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.SigmaManifold

/-!
# Free manifolds glued to pieces along their ends

A free oriented 4-manifold with disjoint cylindrical ends, compact off their tails, and for each
end an oriented free piece with one end, smooth off a set with disjoint translates and smoothly
matched, glue to a closed oriented free space.  All weights see one signature on it, and it is cut
into the manifold and the pieces, stretched before their middle levels.

## Main definitions and results

* `CassonGordon.EndMatching`: the data.
* `CassonGordon.EndMatching.exists_closedModel`: the closed space and its equation.
-/

open Set Function Filter Topology Manifold AlgebraicTopology Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- A free manifold with ends and pieces to be glued to them. -/
structure EndMatching (G A : Type) [CommGroup G] [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A] [MulAction G A] [ContinuousConstSMul G A]
    {κ : Type} (L P N : κ → Type) [∀ j, TopologicalSpace (L j)] [∀ j, MulAction G (L j)]
    [∀ j, TopologicalSpace (P j)] [∀ j, MulAction G (P j)] [∀ j, ContinuousConstSMul G (P j)]
    [∀ j, TopologicalSpace (N j)] [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin 4)) (N j)]
    [∀ j, MulAction G (N j)] (OA : singularChain A 4 → A → Prop)
    (OP : ∀ j, singularChain (P j) 4 → P j → Prop) where
  /-- The action on the manifold is free. -/
  free_first : ∀ (g : G) (x : A), g • x = x → g = 1
  /-- It is smooth. -/
  contMDiff_first : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : A → A)
  /-- The manifold is oriented. -/
  isOrientation_first : IsOrientation OA
  /-- The action keeps the orientation. -/
  mapsOrientation_first : ∀ g : G,
    MapsOrientation ((Homeomorph.smul g : A ≃ₜ A) : C(A, A)) OA OA
  /-- The actions on the pieces are free. -/
  free_piece : ∀ j, ∀ (g : G) (x : P j), g • x = x → g = 1
  /-- The pieces are oriented. -/
  isOrientation_piece : ∀ j, IsOrientation (OP j)
  /-- The actions keep the orientations. -/
  mapsOrientation_piece : ∀ j, ∀ g : G,
    MapsOrientation ((Homeomorph.smul g : P j ≃ₜ P j) : C(P j, P j)) (OP j) (OP j)
  /-- The actions on the smooth parts are smooth. -/
  contMDiff_smooth : ∀ j, ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : N j → N j)
  /-- The smooth parts of the pieces. -/
  incl : ∀ j, N j → P j
  /-- They are open. -/
  isOpenEmbedding_incl : ∀ j, IsOpenEmbedding (incl j)
  /-- They are invariant. -/
  incl_smul : ∀ j, ∀ (g : G) (y : N j), incl j (g • y) = g • incl j y
  /-- The neighbourhoods of the rest. -/
  singularNhd : ∀ j, Set (P j)
  /-- They are open. -/
  isOpen_singularNhd : ∀ j, IsOpen (singularNhd j)
  /-- Their translates are disjoint. -/
  eq_one_of_mem : ∀ j, ∀ g : G, ∀ z ∈ singularNhd j, g • z ∈ singularNhd j → g = 1
  /-- Their translates cover the rest. -/
  exists_smul_mem : ∀ j, ∀ z ∉ range (incl j), ∃ g : G, g • z ∈ singularNhd j
  /-- The ends of the manifold. -/
  first : ∀ j, L j × ℝ → A
  /-- They are open. -/
  isOpenEmbedding_first : ∀ j, IsOpenEmbedding (first j)
  /-- They are disjoint. -/
  disjoint_first : ∀ i j, i ≠ j → Disjoint (range (first i)) (range (first j))
  /-- Their tails are closed. -/
  isClosed_tail : ∀ j t, IsClosed (first j '' (univ ×ˢ Ici t))
  /-- Off the tails the manifold is compact. -/
  isCompact_rest : ∀ t, IsCompact (⋃ j, first j '' (univ ×ˢ Ioi t))ᶜ
  /-- They are equivariant. -/
  first_smul : ∀ j, ∀ (g : G) (l : L j) (t : ℝ), first j (g • l, t) = g • first j (l, t)
  /-- The ends of the pieces. -/
  last : ∀ j, L j × ℝ → P j
  /-- They are ends. -/
  isCylinderEnd_last : ∀ j, IsCylinderEnd (last j)
  /-- They are equivariant. -/
  last_smul : ∀ j, ∀ (g : G) (l : L j) (t : ℝ), last j (g • l, t) = g • last j (l, t)
  /-- The ends of the pieces in their smooth parts. -/
  lastSmooth : ∀ j, L j × ℝ → N j
  /-- They are the ends. -/
  incl_lastSmooth : ∀ j p, incl j (lastSmooth j p) = last j p
  /-- The ends are matched smoothly. -/
  exists_transition : ∀ j p, ∃ φ : A → N j, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ φ (first j p) ∧
    ∀ᶠ q in 𝓝 p, φ (first j q) = lastSmooth j (flipLine q)
  /-- They are matched in orientation. -/
  preserves : ∀ j, MapsOrientation
    ⟨fun p => last j (flipLine p),
      (isCylinderEnd_last j).isOpenEmbedding.continuous.comp continuous_flipLine⟩
    (pullbackOrientation ⟨first j, (isOpenEmbedding_first j).continuous⟩ OA) (OP j)

namespace EndMatching

variable {G A κ : Type} [CommGroup G] [TopologicalSpace A]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A] [MulAction G A] [ContinuousConstSMul G A]
  {L P N : κ → Type} [∀ j, TopologicalSpace (L j)] [∀ j, MulAction G (L j)]
  [∀ j, TopologicalSpace (P j)] [∀ j, MulAction G (P j)] [∀ j, ContinuousConstSMul G (P j)]
  [∀ j, TopologicalSpace (N j)] [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin 4)) (N j)]
  [∀ j, MulAction G (N j)] {OA : singularChain A 4 → A → Prop}
  {OP : ∀ j, singularChain (P j) 4 → P j → Prop} (D : EndMatching G A L P N OA OP)

/-- The end of the manifold. -/
def firstEnd : (Σ j, L j) × ℝ → A := familyEnd D.first

/-- The end of the pieces. -/
def lastEnd : (Σ j, L j) × ℝ → Σ j, P j := familyEnd fun j p => ⟨j, D.last j p⟩

/-- The end of the manifold is an end. -/
theorem isCylinderEnd_firstEnd [Finite κ] : IsCylinderEnd D.firstEnd :=
  isCylinderEnd_familyEnd D.isOpenEmbedding_first D.disjoint_first D.isClosed_tail D.isCompact_rest

/-- The end of the pieces is an end. -/
theorem isCylinderEnd_lastEnd [Finite κ] : IsCylinderEnd D.lastEnd :=
  isCylinderEnd_sigma D.isCylinderEnd_last

/-- The end of the manifold is equivariant. -/
theorem firstEnd_smul (g : G) (p : (Σ j, L j) × ℝ) :
    D.firstEnd (g • p.1, p.2) = g • D.firstEnd p :=
  D.first_smul p.1.1 g p.1.2 p.2

/-- The end of the pieces is equivariant. -/
theorem lastEnd_smul (g : G) (p : (Σ j, L j) × ℝ) :
    D.lastEnd (g • p.1, p.2) = g • D.lastEnd p :=
  congrArg (Sigma.mk p.1.1) (D.last_smul p.1.1 g p.1.2 p.2)

variable [Fintype G] [T2Space A] [SigmaCompactSpace A] [IsManifold (𝓡 4) ∞ A] [Fintype κ]
  [Nonempty κ] [∀ j, CompactSpace (L j)] [∀ j, Nonempty (L j)]
  [∀ j, T2Space (P j)] [∀ j, T2Space (N j)] [∀ j, SigmaCompactSpace (N j)]
  [∀ j, IsManifold (𝓡 4) ∞ (N j)]

include D in
/-- **The closed space.**  It contains the manifold and the pieces as disjoint open sets, with
their orientations, on which the weighted signatures are in the proportion of all free actions. -/
theorem exists_closedModel {χ : G →* Circle} (hχ : Injective χ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X) (O : singularChain X 4 → X → Prop)
      (hO : IsOrientation O) (jA : C(A, X)) (jP : ∀ j, C(P j, X)),
      (∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O) ∧
      (IsOpenEmbedding jA ∧ (∀ (g : G) x, jA (g • x) = g • jA x) ∧ MapsOrientation jA OA O) ∧
      (∀ j, IsOpenEmbedding (jP j) ∧ (∀ (g : G) x, jP j (g • x) = g • jP j x) ∧
        MapsOrientation (jP j) (OP j) O) ∧
      ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
        (Fintype.card G : ℤ) *
            (((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
              (classesIn (range jA) 2) +
            ∑ j, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2)
              w).signatureOn (classesIn (range (jP j)) 2)) =
          (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
            ((Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range jA) 2) +
            ∑ j, (Oriented.selfPairing hO (k := 2) rfl).signatureOn
              (classesIn (range (jP j)) 2)) := by
  classical
  have hE₁ := D.isCylinderEnd_firstEnd
  have hE₂ := D.isCylinderEnd_lastEnd
  have hne : Nonempty (Σ j, L j) :=
    ⟨⟨Classical.arbitrary κ, Classical.arbitrary (L (Classical.arbitrary κ))⟩⟩
  have hcB : ContinuousConstSMul G (Σ j, P j) :=
    ⟨fun g => continuous_sigma fun j => continuous_sigmaMk.comp (continuous_const_smul g)⟩
  set Gl := glueEnds hE₁.isOpenEmbedding hE₂.isOpenEmbedding
  have heq : IsEquivariantGluing G Gl := by
    refine ⟨?_, ?_⟩
    · rintro g _ ⟨p, rfl⟩
      exact ⟨(g • p.1, p.2), D.firstEnd_smul g p⟩
    · rintro g _ ⟨p, rfl⟩
      rw [← D.firstEnd_smul, glueEnds_σ, glueEnds_σ]
      exact D.lastEnd_smul g (flipLine p)
  have : T2Space Gl.Space := t2Space_glueEnds hE₁.isOpenEmbedding hE₂.isOpenEmbedding
    (hE₁.isClosed_tail 0) (hE₂.isClosed_tail 0)
  have : CompactSpace Gl.Space := compactSpace_glueEnds hE₁ hE₂
  let act : MulAction G Gl.Space := gluedAction heq
  have : ContinuousConstSMul G Gl.Space := ⟨fun g => continuous_gluedSMul heq g⟩
  -- the orientation
  let iP : ∀ j, C(P j, Σ j, P j) := fun j => ⟨Sigma.mk j, continuous_sigmaMk⟩
  have hiP : ∀ j, IsOpenEmbedding (iP j) := fun j => IsOpenEmbedding.sigmaMk
  have hagree : OrientationsAgree iP OP := by
    intro i j x y z z' e hz hz'
    obtain rfl : i = j := congrArg Sigma.fst e
    obtain rfl : x = y := (hiP i).injective e
    have h := ((D.isOrientation_piece i).homologousRel hz hz').singularChainPush_compl
      (f := iP i) (hiP i).injective
    rwa [image_singleton] at h
  set OB := gluedOrientation iP OP
  have hOB : IsOrientation OB := isOrientation_gluedOrientation hiP
    (fun x => ⟨x.1, x.2, rfl⟩) D.isOrientation_piece hagree
  have hgB : ∀ g : G, MapsOrientation
      ((Homeomorph.smul g : (Σ j, P j) ≃ₜ Σ j, P j) : C(Σ j, P j, Σ j, P j)) OB OB := fun g =>
    mapsOrientation_gluedOrientation_of_forall (Homeomorph.smul g).injective hOB fun j z x hz => by
      rw [show ((Homeomorph.smul g : (Σ j, P j) ≃ₜ Σ j, P j) : C(Σ j, P j, Σ j, P j)).comp (iP j) =
          (iP j).comp ((Homeomorph.smul g : P j ≃ₜ P j) : C(P j, P j)) from rfl,
        singularChainPush_comp]
      exact mapsOrientation_gluedOrientation (f := iP) (O := OP) j _ _
        (D.mapsOrientation_piece j g z x hz)
  let aC : C((Σ j, L j) × ℝ, A) := ⟨D.firstEnd, hE₁.isOpenEmbedding.continuous⟩
  let bC : C((Σ j, L j) × ℝ, Σ j, P j) :=
    ⟨fun p => D.lastEnd (flipLine p), hE₂.isOpenEmbedding.continuous.comp continuous_flipLine⟩
  have hOA := D.isOrientation_first
  have hOE : IsOrientation (pullbackOrientation aC OA) :=
    hOA.pullback hE₁.isOpenEmbedding.isLocalHomeomorph
  have hflip : Injective (flipLine (L := Σ j, L j)) :=
    LeftInverse.injective (g := flipLine) flipLine_flipLine
  have hbO : MapsOrientation bC (pullbackOrientation aC OA) OB := by
    let fL : ∀ j, C(L j × ℝ, (Σ j, L j) × ℝ) := fun j =>
      ⟨Prod.map (Sigma.mk j) id, continuous_sigmaMk.prodMap continuous_id⟩
    have hfL : ∀ j, IsOpenEmbedding (fL j) := fun j =>
      IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.id
    refine mapsOrientation_of_cover (f := fL)
      (P := fun j => pullbackOrientation ⟨D.first j, (D.isOpenEmbedding_first j).continuous⟩ OA)
      (fun p => ⟨p.1.1, (p.1.2, p.2), rfl⟩)
      (fun j => hOA.pullback (D.isOpenEmbedding_first j).isLocalHomeomorph) hOE hOB
      (fun j => mapsOrientation_pullbackOrientation_of_comp_eq (hfL j).injective (hfL j).isOpenMap
        fun _ => rfl)
      (hE₂.isOpenEmbedding.injective.comp hflip) fun j z x hz => ?_
    rw [show bC.comp (fL j) = (iP j).comp ⟨fun p => D.last j (flipLine p),
      (D.isCylinderEnd_last j).isOpenEmbedding.continuous.comp continuous_flipLine⟩ from rfl,
      singularChainPush_comp]
    exact mapsOrientation_gluedOrientation (f := iP) (O := OP) j _ _ (D.preserves j z x hz)
  obtain ⟨O, hO, hlO, hrO, hsmul⟩ := exists_orientation_glued heq hOA hOB hOE (a := aC) (b := bC)
    Subset.rfl (fun p => inl_end p)
    (mapsOrientation_pullbackOrientation_self hOA hE₁.isOpenEmbedding.injective) hbO
  have hgO : ∀ g : G,
      MapsOrientation ((Homeomorph.smul g : Gl.Space ≃ₜ Gl.Space) : C(Gl.Space, Gl.Space)) O O :=
    fun g => hsmul g (D.mapsOrientation_first g) (hgB g)
  -- the pieces
  obtain ⟨fA, hfA, hfAr, hfAs, hfAid⟩ := hE₁.exists_stretch
  obtain ⟨fB, hfB, hfBr, hfBs, hfBid⟩ := hE₂.exists_stretch
  have hfAsm : ∀ (g : G) x, fA (g • x) = g • fA x := fun g =>
    hfAs (g • ·) (g • ·) (fun p => (D.firstEnd_smul g p).symm) fun x hx ⟨p, hp⟩ =>
      hx ⟨(g⁻¹ • p.1, p.2), (D.firstEnd_smul g⁻¹ p).trans (hp ▸ inv_smul_smul g x)⟩
  have hfBsm : ∀ (g : G) x, fB (g • x) = g • fB x := fun g =>
    hfBs (g • ·) (g • ·) (fun p => (D.lastEnd_smul g p).symm) fun x hx ⟨p, hp⟩ =>
      hx ⟨(g⁻¹ • p.1, p.2), (D.lastEnd_smul g⁻¹ p).trans (hp ▸ inv_smul_smul g x)⟩
  let iA : C(A, Gl.Space) := ⟨Gl.inl, Gl.continuous_inl⟩
  let iB : C(Σ j, P j, Gl.Space) := ⟨Gl.inr, Gl.continuous_inr⟩
  let jA : C(A, Gl.Space) := iA.comp fA
  let jP : ∀ j, C(P j, Gl.Space) := fun j => iB.comp (fB.comp (iP j))
  have hjA : IsOpenEmbedding jA := Gl.isOpenEmbedding_inl.comp hfA
  have hjP : ∀ j, IsOpenEmbedding (jP j) := fun j =>
    Gl.isOpenEmbedding_inr.comp (hfB.comp (hiP j))
  have hjAs : ∀ (g : G) x, jA (g • x) = g • jA x := fun g x =>
    (congrArg Gl.inl (hfAsm g x)).trans (gluedSMul_inl g _).symm
  have hjPs : ∀ j (g : G) x, jP j (g • x) = g • jP j x := fun j g x =>
    (congrArg Gl.inr ((congrArg fB (show (⟨j, g • x⟩ : Σ j, P j) = g • ⟨j, x⟩ from rfl)).trans
      (hfBsm g _))).trans (gluedSMul_inr heq g _).symm
  have hjAo : MapsOrientation jA OA O := fun z x hz => by
    rw [singularChainPush_comp]
    exact hlO _ _ (mapsOrientation_of_eqOn_tail hE₁ hfA hfAid (by norm_num) hOA z x hz)
  have hjPo : ∀ j, MapsOrientation (jP j) (OP j) O := fun j z x hz => by
    rw [singularChainPush_comp, singularChainPush_comp]
    exact hrO _ _ (mapsOrientation_of_eqOn_tail hE₂ hfB hfBid (by norm_num) hOB _ _
      (mapsOrientation_gluedOrientation (f := iP) (O := OP) j z x hz))
  have hinv : ∀ {Y : Type} [TopologicalSpace Y] [MulAction G Y] (f : C(Y, Gl.Space)),
      (∀ (g : G) x, f (g • x) = g • f x) → ∀ g : G, g • range f = range f := fun f hf g => by
    ext q
    rw [mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun ⟨x, hx⟩ => ⟨g • x, by rw [hf, hx, smul_inv_smul]⟩,
      fun ⟨x, hx⟩ => ⟨g⁻¹ • x, by rw [hf, hx]⟩⟩
  have hU : range jA = firstCore hE₁.isOpenEmbedding hE₂.isOpenEmbedding := by
    show range (Gl.inl ∘ fA) = _
    rw [range_comp, hfAr]
    rfl
  have hU' : ⋃ j, range (jP j) = secondCore hE₁.isOpenEmbedding hE₂.isOpenEmbedding univ := by
    show _ = Gl.inr '' (univ \ _)
    rw [← compl_eq_univ_sdiff, ← hfBr]
    ext q
    constructor
    · intro h
      obtain ⟨j, x, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, mem_range_self (⟨j, x⟩ : Σ j, P j), rfl⟩
    · rintro ⟨_, ⟨⟨j, x⟩, rfl⟩, rfl⟩
      exact mem_iUnion.2 ⟨j, x, rfl⟩
  have hdisj : Pairwise (onFun Disjoint fun j => range (jP j)) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact hij (congrArg Sigma.fst (hfB.injective (Gl.inr_injective e))).symm
  have hUU' : Disjoint (range jA) (⋃ j, range (jP j)) := by
    rw [hU, hU']
    exact disjoint_firstCore_secondCore univ
  have hcov : range jA ∪ (⋃ j, range (jP j)) ∪
      seam hE₁.isOpenEmbedding hE₂.isOpenEmbedding = univ := by
    rw [hU, hU', ← iUnion_const (ι := Unit) (secondCore _ _ univ)]
    exact firstCore_union_secondCore_union_seam (iUnion_const _)
  -- the smooth part
  obtain ⟨csN, imN, hsig⟩ := Manifold.exists_sigma N
    (fun _ => EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
    fun _ _ => ContinuousLinearEquiv.refl ℝ _
  have hmk : ∀ j, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (Sigma.mk (β := N) j) := fun j q => by
    have : Nonempty (N j) := ⟨q⟩
    refine ⟨{ toPartialEquiv := Set.InjOn.toPartialEquiv (Sigma.mk (β := N) j) univ
                sigma_mk_injective.injOn
              open_source := isOpen_univ
              open_target := isOpenMap_sigmaMk _ isOpen_univ
              contMDiffOn_toFun := (hsig j).1.contMDiffOn
              contMDiffOn_invFun := ?_ }, mem_univ q, fun _ _ => rfl⟩
    rintro _ ⟨y, -, rfl⟩
    obtain ⟨f, hf, hf'⟩ := (hsig j).2 y
    refine (hf.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(IsOpenEmbedding.sigmaMk (σ := N) (i := j)).isOpenMap.image_mem_nhds
      (x := y) univ_mem] with z hz
    obtain ⟨v, -, rfl⟩ := hz
    rw [hf']
    exact ((sigma_mk_injective (β := N) (i := j)).injOn).leftInvOn_invFunOn (mem_univ v)
  let incS : (Σ j, N j) → Σ j, P j := Sigma.map id D.incl
  have hincS : IsOpenEmbedding incS :=
    (isOpenEmbedding_sigmaMap injective_id).2 D.isOpenEmbedding_incl
  let bS : (Σ j, L j) × ℝ → Σ j, N j := familyEnd fun j p => ⟨j, D.lastSmooth j p⟩
  have hbSi : incS ∘ bS = D.lastEnd :=
    funext fun p => congrArg (Sigma.mk p.1.1) (D.incl_lastSmooth p.1.1 _)
  have hbS : IsOpenEmbedding bS :=
    IsOpenEmbedding.of_comp _ hincS (by rw [hbSi]; exact hE₂.isOpenEmbedding)
  have hbStail : IsClosed (bS '' (univ ×ˢ Ici 0)) := by
    have e : bS '' (univ ×ˢ Ici 0) = incS ⁻¹' (D.lastEnd '' (univ ×ˢ Ici 0)) := by
      rw [← hbSi, image_comp, preimage_image_eq _ hincS.injective]
    rw [e]
    exact (hE₂.isClosed_tail 0).preimage hincS.continuous
  set S := glueEnds hE₁.isOpenEmbedding hbS
  have hσ : ∀ x ∈ S.U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ S.σ x := by
    rintro _ ⟨⟨⟨j, l⟩, t⟩, rfl⟩
    obtain ⟨φ, hφ, hev⟩ := D.exists_transition j (l, t)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 4) _ hφ (hmk j _)) ?_
    show ∀ᶠ x in 𝓝 (D.first j (l, t)), _
    rw [← (D.isOpenEmbedding_first j).map_nhds_eq, eventually_map]
    filter_upwards [hev] with q hq
    have h := glueEnds_σ (ha := hE₁.isOpenEmbedding) (hb := hbS) (⟨j, q.1⟩, q.2)
    exact (h.trans (congrArg (Sigma.mk j) hq.symm)).symm
  have hS : S.IsSmooth (𝓡 4) ∞ := by
    refine ⟨fun x hx => (hσ x hx).contMDiffAt, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hmem : D.firstEnd (flipLine p) ∈ S.U := mem_range_self _
    have e : S.σ (D.firstEnd (flipLine p)) = bS p := by rw [glueEnds_σ, flipLine_flipLine]
    rw [← e]
    refine ((hσ _ hmem).contMDiffAt_comp_iff).1 (contMDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [S.U.2.mem_nhds hmem] with y hy
    exact S.τ_σ y hy
  have : IsManifold (𝓡 4) ∞ S.Space := OpenGluing.isManifold hS
  have : T2Space S.Space :=
    t2Space_glueEnds hE₁.isOpenEmbedding hbS (hE₁.isClosed_tail 0) hbStail
  have : SigmaCompactSpace S.Space := by
    refine isSigmaCompact_univ_iff.1 ?_
    rw [← S.surjective_proj.range_eq]
    exact isSigmaCompact_range S.continuous_proj
  have hbSs : ∀ (g : G) p, bS (g • p.1, p.2) = g • bS p := fun g p =>
    hincS.injective (((congrFun hbSi (g • p.1, p.2)).trans (D.lastEnd_smul g p)).trans
      ((congrArg (g • ·) (congrFun hbSi p).symm).trans
        (congrArg (Sigma.mk _) (D.incl_smul _ g _)).symm))
  have heqS : IsEquivariantGluing G S := by
    refine ⟨?_, ?_⟩
    · rintro g _ ⟨p, rfl⟩
      exact ⟨(g • p.1, p.2), D.firstEnd_smul g p⟩
    · rintro g _ ⟨p, rfl⟩
      rw [← D.firstEnd_smul, glueEnds_σ, glueEnds_σ]
      exact hbSs g (flipLine p)
  let actS : MulAction G S.Space := gluedAction heqS
  have hsmS : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : S.Space → S.Space) := fun g =>
    OpenGluing.contMDiff_desc hS (f := fun x => S.inl (g • x)) (g := fun y => S.inr (g • y))
      (fun x hx => S.inl_eq_inr_iff.2 ⟨heqS.smul_mem g x hx, heqS.σ_smul g x hx⟩)
      ((OpenGluing.contMDiff_inl hS).comp (D.contMDiff_first g))
      ((OpenGluing.contMDiff_inr hS).comp fun ⟨j, y⟩ =>
        ((hmk j y).contMDiffAt_comp_iff).1
          (((hmk j).contMDiff.comp (D.contMDiff_smooth j g)) y))
  let fS : C(Σ j, N j, Gl.Space) := iB.comp ⟨incS, hincS.continuous⟩
  have hfS : IsOpenEmbedding fS := Gl.isOpenEmbedding_inr.comp hincS
  have hagS : ∀ x ∈ S.U, iA x = fS (S.σ x) := by
    rintro _ ⟨p, rfl⟩
    show Gl.inl _ = Gl.inr (incS (S.σ _))
    rw [glueEnds_σ, show incS (bS (flipLine p)) = D.lastEnd (flipLine p) from congrFun hbSi _]
    exact inl_end p
  let e := S.desc iA fS
  have hinr : ∀ y, e (S.inr y) = fS y := S.desc_inr hagS
  have hec : Continuous e := continuous_def.2 fun V hV => by
    rw [S.isOpen_iff]
    refine ⟨hV.preimage iA.continuous, ?_⟩
    rw [show S.inr ⁻¹' (e ⁻¹' V) = fS ⁻¹' V from ext fun y => by
      show e (S.inr y) ∈ V ↔ fS y ∈ V
      rw [hinr]]
    exact hV.preimage fS.continuous
  have hei : Injective e := S.injective_desc hagS Gl.inl_injective hfS.injective fun x y h => by
    obtain ⟨p, rfl, hp⟩ := exists_of_inl_eq_inr h
    refine ⟨mem_range_self p, hincS.injective ?_⟩
    rw [glueEnds_σ]
    exact (congrFun hbSi _).trans hp
  have heo : IsOpenMap e := fun V hV => by
    have himg : e '' V = iA '' (S.inl ⁻¹' V) ∪ fS '' (S.inr ⁻¹' V) := by
      ext x
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨u | v, rfl⟩ := S.surjective_proj s
        · exact Or.inl ⟨u, hs, rfl⟩
        · exact Or.inr ⟨v, hs, (hinr v).symm⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨_, hu, rfl⟩
        · exact ⟨_, hv, hinr v⟩
    rw [himg]
    exact (Gl.isOpenEmbedding_inl.isOpenMap _ (hV.preimage S.continuous_inl)).union
      (hfS.isOpenMap _ (hV.preimage S.continuous_inr))
  have he : IsOpenEmbedding e := .of_continuous_injective_isOpenMap hec hei heo
  have hee : ∀ (g : G) (y : S.Space), e (g • y) = g • e y := fun g y => by
    obtain ⟨u | v, rfl⟩ := S.surjective_proj y
    · exact (congrArg e (gluedSMul_inl g u)).trans (gluedSMul_inl g u).symm
    · refine ((congrArg e (gluedSMul_inr heqS g v)).trans (hinr _)).trans ?_
      refine Eq.trans ?_ (congrArg (g • ·) (hinr v)).symm
      exact (congrArg Gl.inr (congrArg (Sigma.mk v.1) (D.incl_smul v.1 g v.2))).trans
        (gluedSMul_inr heq g (incS v)).symm
  let UC : Set Gl.Space := Gl.inr '' ⋃ j, Sigma.mk j '' D.singularNhd j
  have hUCo : IsOpen UC := Gl.isOpenEmbedding_inr.isOpenMap _
    (isOpen_iUnion fun j => isOpenMap_sigmaMk _ (D.isOpen_singularNhd j))
  have hUCd : ∀ g : G, ∀ x ∈ UC, g • x ∈ UC → g = 1 := by
    rintro g _ ⟨_, hu, rfl⟩ ⟨_, hv, e'⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hu
    obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hv
    have e'' : (⟨j, y⟩ : Σ j, P j) = ⟨i, g • x⟩ :=
      Gl.inr_injective (e'.trans (gluedSMul_inr heq g _))
    obtain rfl : j = i := congrArg Sigma.fst e''
    exact D.eq_one_of_mem j g x hx (sigma_mk_injective e'' ▸ hy)
  have hUCc : ∀ x ∈ (range e)ᶜ, ∃ g : G, g • x ∈ UC := by
    intro x hx
    obtain ⟨u | ⟨j, z⟩, rfl⟩ := Gl.surjective_proj x
    · exact absurd ⟨S.inl u, rfl⟩ hx
    obtain ⟨g, hg⟩ := D.exists_smul_mem j z fun ⟨y, hy⟩ =>
      hx ⟨S.inr ⟨j, y⟩, (hinr _).trans (congrArg (fun v => Gl.inr (⟨j, v⟩ : Σ j, P j)) hy)⟩
    exact ⟨g, ⟨j, g • z⟩, mem_iUnion.2 ⟨j, g • z, hg, rfl⟩, (gluedSMul_inr heq g ⟨j, z⟩).symm⟩
  have hfree : ∀ (g : G) (x : Gl.Space), g • x = x → g = 1 := fun g x hx => by
    by_contra hg
    refine gluedSMul_ne heq (fun y e => hg (D.free_first g y e)) (fun ⟨j, y⟩ e => hg ?_) x hx
    exact D.free_piece j g y (sigma_mk_injective e)
  -- the equation
  refine ⟨Gl.Space, inferInstance, inferInstance, inferInstance, act, inferInstance, O, hO, jA, jP,
    hgO, ⟨hjA, hjAs, hjAo⟩, fun j => ⟨hjP j, hjPs j, hjPo j⟩, fun w hu hw => ?_⟩
  have h := Oriented.card_mul_signatureOn_weighted_of_free hχ hO hgO hfree (C := (range e)ᶜ)
    he.isOpen_range.isClosed_compl
    (fun g x hx ⟨y, hy⟩ => hx ⟨g⁻¹ • y, by rw [hee, hy, inv_smul_smul]⟩)
    hUCo hUCd hUCc hsmS he hee (compl_compl _).symm hu hw
  have hcut : ∀ u : MonoidAlgebra ℚ G, IsUnit u → u.mapDomain (·⁻¹) = u →
      ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Gl.Space 2)
          u).signatureOn ⊤ =
        ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Gl.Space 2)
            u).signatureOn (classesIn (range jA) 2) +
          ∑ j, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Gl.Space 2)
            u).signatureOn (classesIn (range (jP j)) 2) := fun u hu' hw' => by
    rw [Oriented.signatureOn_weighted_of_cut hO hgO (by norm_num) rfl even_two hu' hw'
        hjA.isOpen_range (isOpen_iUnion fun j => (hjP j).isOpen_range) isOpen_seam hcov hUU'
        (hinv jA hjAs) (fun g => by
          rw [smul_set_iUnion]
          exact iUnion_congr fun j => hinv (jP j) (hjPs j) g)
        (fun b hb h _ => coboundariesOn_seam hb (hU ▸ h)),
      signatureOn_weighted_classesIn_iUnion hO hgO (by norm_num) rfl even_two
        (fun j => (hjP j).isOpen_range) hdisj (fun j => hinv (jP j) (hjPs j)) hw']
  have h1 := hcut 1 isUnit_one (by simp [MonoidAlgebra.one_def])
  simp only [LinearMap.BilinForm.weighted_one] at h1
  rwa [hcut w hu hw, h1] at h

end EndMatching

end CassonGordon
