import Canon.Bordism.Higher.Postcompose
import Canon.CobordismSingularities.Proofs.Assembly.Constancy.LabelSplit
import Canon.Lemmas.Bordism.Higher.SignedCount
import Canon.Lemmas.Bordism.Higher.StrBox
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Objects of bordisms with a structure in a vector bundle

An object of the `n`-dimensional bordisms with a structure in a bundle is a proper family over
an open box that is étale over it, so finitely many sheets over a convex set. Contracting the
values of the structure along each sheet joins the object to a union of bordisms each of which is
the image of a framed one under the inclusion of one fibre.

## Main definitions

* `CobordismSingularities.Structured.Objects.fibreMap`: the inclusion of one fibre.

## Main results

* `CobordismSingularities.Structured.Objects.exists_sheets`: the sheets.
* `CobordismSingularities.Structured.Objects.exists_framedPath`: the path.
-/

open Bundle HigherBord Topology Set

noncomputable section

namespace CobordismSingularities.Structured.Objects

variable {r n : ℕ}

/-- The only point of the extended simplex of dimension zero. -/
def vertex₀ : ExtSimplex 0 := ⟨fun _ => 1, by simp⟩

/-- The extended simplex of dimension zero is one point. -/
theorem eq_vertex₀ (s : ExtSimplex 0) : s = vertex₀ :=
  Subsingleton.elim s vertex₀

variable (σ : PBordSimplex r n n (fun _ => 0) 0)

/-- The box of times of an object. -/
def timeBox : Set (Fin n → ℝ) := {t | (t, vertex₀) ∈ boxFamily σ.I}

/-- The box of times is convex. -/
theorem convex_timeBox : Convex ℝ (timeBox σ) := by
  rintro t ht t' ht' a b ha hb hab i
  exact (convex_Ioo _ _) (ht i) (ht' i) ha hb hab

/-- The box of times is open. -/
theorem isOpen_timeBox : IsOpen (timeBox σ) := by
  have : timeBox σ = Set.univ.pi fun i =>
      Ioo ((σ.I i).a 0 vertex₀) ((σ.I i).b (Fin.last 0) vertex₀) := by
    ext t
    simp [timeBox, boxFamily]
  rw [this]
  exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo

/-- The box of times is not empty. -/
theorem nonempty_timeBox : (timeBox σ).Nonempty :=
  ⟨fun i => ((σ.I i).a 0 vertex₀ + (σ.I i).b 0 vertex₀) / 2, fun i => by
    have h := (σ.I i).lt 0 vertex₀
    exact ⟨by linarith, by show _ < (σ.I i).b 0 vertex₀; linarith⟩⟩

/-- The time of a point of an object. -/
def time (x : σ.M) : timeBox σ :=
  ⟨x.1.2.1, by
    show (x.1.2.1, vertex₀) ∈ boxFamily σ.I
    exact eq_vertex₀ x.1.2.2 ▸ σ.subset_box x.1 x.2⟩

/-- The time is continuous. -/
theorem continuous_time : Continuous (time σ) :=
  (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The time as a linear form on the ambient space. -/
def timeL (r n : ℕ) : Ambient r n 0 →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin 1 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin n → ℝ) × (Fin 1 → ℝ)))

/-- An object has local equations that together with the times are a chart. -/
theorem exists_equation (hn : 0 < n) {x : Total r n 0} (hx : x ∈ σ.M) :
    ∃ (c : ℕ) (F : Ambient r n 0 → Fin c → ℝ),
      IsLocalEquation (Total.toAmbient '' σ.M) x.toAmbient F ∧
      Function.Bijective ((fderiv ℝ F x.toAmbient).prod (timeL r n)) := by
  have hb := σ.subset_box x hx ⟨0, hn⟩
  obtain ⟨hx', c, F, hc, hF, -, hsurj⟩ := σ.cut_submersive ⟨0, hn⟩ 0 x hx hb.1.le hb.2.le
  have hdF : Function.Surjective (fderiv ℝ F x.toAmbient) := hF.2.1
  have hs : Function.Surjective ((fderiv ℝ F x.toAmbient).prod (timeL r n)) := by
    rintro ⟨a, w⟩
    obtain ⟨e₀, he₀⟩ := hdF a
    obtain ⟨e₁, he₁, hp⟩ := hsurj (fun j => (w - timeL r n e₀) j.1, 0)
      ⟨trivial, Submodule.zero_mem _⟩
    refine ⟨e₀ + e₁, Prod.ext ?_ ?_⟩
    · show fderiv ℝ F x.toAmbient (e₀ + e₁) = a
      rw [map_add, he₁, add_zero, he₀]
    · show timeL r n (e₀ + e₁) = w
      rw [map_add]
      funext j
      have := congrFun (congrArg Prod.fst hp) ⟨j, Nat.zero_le _⟩
      show timeL r n e₀ j + e₁.2.1 j = w j
      rw [show e₁.2.1 j = (w - timeL r n e₀) j from this, Pi.sub_apply]
      ring
  refine ⟨c, F, hF, ?_, hs⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((fderiv ℝ F x.toAmbient).prod (timeL r n)).toLinearMap) ?_).2 hs
  rw [← hc]
  simp [Module.finrank_prod]

/-- The time is a local homeomorphism. -/
theorem isLocalHomeomorph_time (hn : 0 < n) : IsLocalHomeomorph (time σ) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨c, F, hF, hbij⟩ := exists_equation σ hn x.2
  obtain ⟨V, B, ψ, hV, hxV, hB, -, -, hψ, hψM, huniq, -⟩ :=
    hF.exists_graph ⟨x.1, x.2, rfl⟩ (timeL r n) hbij
  let U : Set σ.M := {y | y.1.toAmbient ∈ V}
  have hU : IsOpen U := hV.preimage (Total.continuous_toAmbient.comp continuous_subtype_val)
  refine ⟨U, hU.mem_nhds hxV, ?_⟩
  have hmem : ∀ y : U, timeL r n y.1.1.toAmbient ∈ B ∧
      ψ (timeL r n y.1.1.toAmbient) = y.1.1.toAmbient := fun y =>
    huniq _ ⟨⟨y.1.1, y.1.2, rfl⟩, y.2⟩
  let W : Set (timeBox σ) := {t | t.1 ∈ B}
  have hW : IsOpen W := hB.preimage continuous_subtype_val
  choose g hgM hgψ using fun t : W => (hψM _ t.2).1.1
  let inv : W → U := fun t =>
    ⟨⟨g t, hgM t⟩, show (g t).toAmbient ∈ V from hgψ t ▸ (hψM _ t.2).1.2⟩
  have hinv : Continuous inv := by
    refine Continuous.subtype_mk (Continuous.subtype_mk
      (Total.isInducing_toAmbient.continuous_iff.2 ?_) _) _
    exact (hψ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun t => t.2).congr fun t => (hgψ t).symm
  let e : U ≃ₜ W :=
    { toFun := fun y => ⟨time σ y.1, (hmem y).1⟩
      invFun := inv
      left_inv := fun y => Subtype.ext (Subtype.ext (Total.toAmbient_injective
        ((hgψ _).trans (hmem y).2)))
      right_inv := fun t => Subtype.ext (Subtype.ext (by
        show timeL r n (g t).toAmbient = t.1.1
        rw [hgψ]
        exact (hψM _ t.2).2))
      continuous_toFun := ((continuous_time σ).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := hinv }
  exact hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- Over a compact set of times an object is compact. -/
theorem isCompact_preimage_time {K : Set (timeBox σ)} (hK : IsCompact K) :
    IsCompact (time σ ⁻¹' K) := by
  rw [IsInducing.subtypeVal.isCompact_iff]
  let j : timeBox σ → (Fin n → ℝ) × ExtSimplex 0 := fun t => (t.1, vertex₀)
  have hj : Continuous j := by fun_prop
  have e : Subtype.val '' (time σ ⁻¹' K) = σ.M ∩ Prod.snd ⁻¹' (j '' K) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, time σ y, hy, Prod.ext rfl (eq_vertex₀ _).symm⟩
    · rintro ⟨hz, t, ht, htz⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      show time σ ⟨z, hz⟩ ∈ K
      convert ht using 1
      exact Subtype.ext (congrArg Prod.fst htz).symm
  rw [e]
  exact σ.proper _ (by rintro _ ⟨t, -, rfl⟩; exact t.2) (hK.image hj)

/-- The time is a covering. -/
theorem isCoveringMap_time (hn : 0 < n) : IsCoveringMap (time σ) := by
  have hloc := isLocalHomeomorph_time σ hn
  have hprop : IsProperMap (time σ) :=
    isProperMap_iff_isCompact_preimage.2
      ⟨continuous_time σ, fun _ hK => isCompact_preimage_time σ hK⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun t _ => ?_)
    hloc.isLocalHomeomorphOn
  exact (isCompact_preimage_time σ isCompact_singleton).finite
    (.of_openPartialHomeomorph (time σ) subset_rfl fun e _ => by
      obtain ⟨φ, hφ, h⟩ := hloc e
      exact ⟨φ, hφ, h.symm⟩)

/-- **An object is finitely many sheets over its box of times.** -/
theorem exists_sheets (hn : 0 < n) :
    ∃ (m : ℕ) (G : timeBox σ × Fin m ≃ₜ σ.M), ∀ z, time σ (G z) = z.1 := by
  have hcov := isCoveringMap_time σ hn
  have : ContractibleSpace (timeBox σ) :=
    (convex_timeBox σ).contractibleSpace (nonempty_timeBox σ)
  have : SimplyConnectedSpace (timeBox σ) := .ofContractible _
  have : LocallyPathConnectedSpace (timeBox σ) := (isOpen_timeBox σ).locallyPathConnectedSpace
  let c : timeBox σ := ⟨_, (nonempty_timeBox σ).some_mem⟩
  have hfin : (time σ ⁻¹' {c}).Finite := by
    have := (hcov c).discreteTopology_fiber
    have hK : IsCompact (time σ ⁻¹' {c}) := isCompact_preimage_time σ isCompact_singleton
    exact hK.finite ⟨this⟩
  obtain ⟨m, ι, hι⟩ := hfin.fin_embedding
  have hιc : ∀ i, time σ (ι i) = c := fun i => hι.le ⟨i, rfl⟩
  choose s hs0 hsT using fun i =>
    (hcov.existsUnique_continuousMap_lifts (ContinuousMap.id (timeBox σ)) c (ι i) (hιc i)).exists
  let g : timeBox σ × Fin m → σ.M := fun z => s z.2 z.1
  have hg : ∀ z, time σ (g z) = z.1 := fun z => congrFun (hsT z.2) z.1
  have hloc : IsLocalHomeomorph g := by
    refine IsLocalHomeomorph.of_comp ?_ hcov.isLocalHomeomorph ?_
    · have h : (time σ ∘ g) = Prod.fst := funext hg
      rw [h, isLocalHomeomorph_iff_isOpenEmbedding_restrict]
      intro z
      refine ⟨univ ×ˢ {z.2}, ((isOpen_univ).prod (isOpen_discrete _)).mem_nhds ⟨trivial, rfl⟩, ?_⟩
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop) ?_ ?_
      · intro u v huv
        exact Subtype.ext (Prod.ext huv
          ((u.2.2 : _ = _).trans (v.2.2 : _ = _).symm))
      · exact isOpenMap_fst.comp ((isOpen_univ.prod (isOpen_discrete _)).isOpenMap_subtype_val)
    · exact continuous_prod_of_discrete_right.2 fun i => (s i).continuous
  have hinj : Function.Injective g := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    obtain rfl : a = b := (hg (a, i)).symm.trans ((congrArg (time σ) h).trans (hg (b, j)))
    have := hcov.eq_of_comp_eq (g₁ := s i) (g₂ := s j) (s i).continuous (s j).continuous
      ((hsT i).trans (hsT j).symm) a h
    have h0 := congrFun this c
    rw [hs0, hs0] at h0
    rw [ι.injective h0]
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨F, ⟨hF0, hFT⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
      (ContinuousMap.id (timeBox σ)) (time σ x) x rfl
    obtain ⟨i, hi⟩ := hι.ge (show F c ∈ time σ ⁻¹' {c} from congrFun hFT c)
    have := hcov.eq_of_comp_eq (g₁ := s i) (g₂ := F) (s i).continuous F.continuous
      ((hsT i).trans hFT.symm) c ((hs0 i).trans hi)
    exact ⟨(time σ x, i), (congrFun this _).trans hF0⟩
  exact ⟨m, hloc.toHomeomorphOfBijective ⟨hinj, hsurj⟩, hg⟩

/-- The vertical vectors of an object, read by their times. -/
def timeEquiv (hn : 0 < n) (x : σ.M) :
    verticalSpace σ.M x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofBijective ((LinearMap.snd ℝ _ _).comp (Submodule.subtype _))
    (by
      let f : verticalSpace σ.M x.1 →ₗ[ℝ] (Fin n → ℝ) :=
        (LinearMap.snd ℝ _ _).comp (Submodule.subtype _)
      suffices h : Function.Injective f from
        ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          ((σ.finrank_verticalSpace x.2).trans (Module.finrank_fin_fun ℝ).symm)).1 h⟩
      rw [injective_iff_map_eq_zero]
      intro v hv
      obtain ⟨c, F, hF, hbij⟩ := exists_equation σ hn x.2
      let e : Ambient r n 0 := (v.1.1, v.1.2, 0)
      have he : e ∈ tangentSpace (Total.toAmbient '' σ.M) x.1.toAmbient := v.2
      rw [tangentSpace_eq_ker hF ⟨x.1, x.2, rfl⟩] at he
      have h0 : e = 0 := hbij.1 (show ((fderiv ℝ F x.1.toAmbient).prod (timeL r n)) e =
        ((fderiv ℝ F x.1.toAmbient).prod (timeL r n)) 0 by
          rw [map_zero]
          exact Prod.ext he hv)
      exact Subtype.ext (Prod.ext (congrArg (fun a : Ambient r n 0 => a.1) h0) hv))).trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The inclusion of the trivial bundle over a point at one fibre. -/
def fibreMap (x : X) (φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E x) (l : ℕ)
    (p : ExtSimplex l ×
      TotalSpace (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n)))) :
    TotalSpace F E :=
  TotalSpace.mk' F x (φ p.2.snd)

/-- The inclusion at one fibre is fibrewise an isomorphism. -/
theorem isFibrewiseIso_fibreMap (x : X) (φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E x) (l : ℕ) :
    IsFibrewiseIso (fibreMap (F := F) x φ l) := by
  refine ⟨?_, fun _ _ => x, fun _ _ => φ, continuous_const, fun _ => rfl⟩
  let e := trivializationAt F E x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
  let L := e.continuousLinearEquivAt ℝ x hx
  have hφ : Continuous fun v : EuclideanSpace ℝ (Fin n) => L.symm (L (φ v)) :=
    L.symm.continuous.comp
      ((L.toLinearEquiv.toLinearMap.comp φ.toLinearMap).continuous_of_finiteDimensional)
  have hv : Continuous fun p : ExtSimplex l ×
      TotalSpace (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) =>
      p.2.snd :=
    continuous_snd.comp ((Trivial.homeomorphProd _ _).continuous.comp continuous_snd)
  exact ((FiberBundle.continuous_totalSpaceMk F E x).comp (hφ.comp hv)).congr fun p =>
    congrArg (TotalSpace.mk' F x) (L.symm_apply_apply _)

/-- **An object is, up to a path, a union of framed objects put in at single fibres.** -/
theorem exists_framedPath (hn : 0 < n) (φ : ∀ x, EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E x)
    (o : StableStrTuple F E n n 1 (fun _ => 0) 0) :
    ∃ (m : ℕ) (P : StableStrTuple F E n n m (fun _ => 0) 1),
      P.1.1 = (o.spatial fun _ : Fin 2 => (0 : Fin 1)).1.1 ∧
      (∀ β, ∀ z ∈ P.1.2 β, TotalInf.map (fun _ : Fin 2 => (0 : Fin 1)) z.1.1 ∈
        GraphInf.support F E (o.1.2 0)) ∧
      ⋃ β, (P.spatial fun _ : Fin 1 => (0 : Fin 2)).1.2 β = o.1.2 0 ∧
      ∀ β, ∃ (x : X) (q : StableStrTuple (EuclideanSpace ℝ (Fin n))
          (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n 1 (fun _ => 0) 0),
        q.1.1 = o.1.1 ∧ (P.spatial fun _ : Fin 1 => (1 : Fin 2)).1.2 β =
          (q.postcomp (fibreMap x (φ x) 0) (isFibrewiseIso_fibreMap x (φ x) 0)).1.2 0 := by
  obtain ⟨⟨R, hR⟩, -⟩ := o.2
  obtain ⟨σ, hσI, hσG⟩ := hR 0
  obtain ⟨m, G, hG⟩ := exists_sheets σ.toPBordSimplex hn
  let B := timeBox σ.toPBordSimplex
  let Z := B × Fin m
  let W := EuclideanSpace ℝ (Fin n)
  let L := timeEquiv σ.toPBordSimplex hn
  have hLc : Continuous fun q : verticalBundle σ.M =>
      TotalSpace.mk' W (E := Trivial Z W) (G.symm ⟨q.1.1, q.2.1⟩)
        (L ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :=
    (Trivial.homeomorphProd Z W).symm.continuous.comp
      ((G.symm.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        ((PiLp.continuous_toLp 2 _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
  let τ : StrSimplex W (Trivial Z W) R n n (fun _ => 0) 0 :=
    StrSimplex.ofContinuous σ.toPBordSimplex (fun x => G.symm x) G.symm.continuous L hLc
  let Φ₀ : TotalSpace W (Trivial Z W) → TotalSpace F E := fun p =>
    TotalSpace.mk' F (σ.base (G p.proj)) (σ.triv (G p.proj) ((L (G p.proj)).symm p.snd))
  have hΦ₀ : Continuous Φ₀ := by
    let f := fun q : verticalBundle σ.M =>
      (TotalSpace.mk' W (⟨q.1.1, q.2.1⟩ : σ.M) (L ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :
        TotalSpace W (Bundle.Pullback τ.base (Trivial Z W)))
    have hf : IsHomeomorph f := τ.isHomeomorph_triv
    let lift := fun p : TotalSpace W (Trivial Z W) =>
      (TotalSpace.mk' W (G p.proj) p.snd : TotalSpace W (Bundle.Pullback τ.base (Trivial Z W)))
    have hp := (Trivial.homeomorphProd Z W).continuous
    have hlift : Continuous lift := by
      refine (inducing_pullbackTotalSpaceEmbedding (F := W) (E := Trivial Z W)
        τ.base).continuous_iff.2 ?_
      refine (G.continuous.comp (continuous_fst.comp hp)).prodMk (continuous_id.congr fun p => ?_)
      show p = (⟨G.symm (G p.proj), p.snd⟩ : TotalSpace W (Trivial Z W))
      rw [G.symm_apply_apply]
    refine (σ.continuous_triv.comp (hf.homeomorph.symm.continuous.comp hlift)).congr fun p => ?_
    let q₀ : verticalBundle σ.M :=
      ⟨((G p.proj).1, ((L (G p.proj)).symm p.snd).1), (G p.proj).2,
        ((L (G p.proj)).symm p.snd).2⟩
    have hq : f q₀ = lift p :=
      congrArg (TotalSpace.mk' W (G p.proj)) ((L (G p.proj)).apply_symm_apply p.snd)
    show σ.total (hf.homeomorph.symm (lift p)) = σ.total q₀
    rw [← hq]
    exact congrArg σ.total (hf.homeomorph.symm_apply_apply q₀)
  have hback : ∀ q : verticalBundle σ.M, Φ₀ (τ.total q) = σ.total q := fun q => by
    have key : ∀ (x' x : σ.M) (_ : x' = x) (v : verticalSpace σ.M x.1),
        TotalSpace.mk' F (σ.base x') (σ.triv x' ((L x').symm (L x v))) =
          TotalSpace.mk' F (σ.base x) (σ.triv x v) := by
      rintro x' _ rfl v
      rw [LinearEquiv.symm_apply_apply]
    exact key _ _ (G.apply_symm_apply _) _
  let U : Fin m → Set Z := fun β => Prod.snd ⁻¹' {β}
  have hU : ∀ β, IsClopen (U β) := fun β => (isClopen_discrete _).preimage continuous_snd
  choose τ' hτI hτG using fun β => Constancy.exists_restrict τ (hU β)
  let q : StableStrTuple W (Trivial Z W) n n m (fun _ => 0) 0 :=
    ⟨(σ.I, fun β => τ.graphInf ∩ {z | z.2.proj ∈ U β}),
      ⟨R, fun β => ⟨τ' β, hτI β, hτG β⟩⟩, fun β β' hne => Set.disjoint_left.2 <| by
        rintro _ ⟨z, ⟨⟨v, rfl⟩, hz⟩, rfl⟩ ⟨z', ⟨⟨v', rfl⟩, hz'⟩, he⟩
        have hx : v'.1.1 = v.1.1 := Total.toInf_injective he
        refine hne ?_
        calc β = (τ.base ⟨v.1.1, v.2.1⟩).2 := (hz : _ = β).symm
          _ = (τ.base ⟨v'.1.1, v'.2.1⟩).2 := by simp only [hx]
          _ = β' := hz'⟩
  let c : B := ⟨_, (nonempty_timeBox σ.toPBordSimplex).some_mem⟩
  let w : ExtSimplex 1 → unitInterval := fun s =>
    ⟨Real.smoothTransition (s.1 1), Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hw : Continuous w :=
    (Real.smoothTransition.continuous.comp
      ((continuous_apply 1).comp continuous_subtype_val)).subtype_mk _
  let κ : ExtSimplex 1 → Z → Z := fun s z =>
    (⟨(1 - (w s : ℝ)) • z.1.1 + (w s : ℝ) • c.1,
      convex_timeBox σ.toPBordSimplex z.1.2 c.2 (sub_nonneg.2 (w s).2.2) (w s).2.1
        (sub_add_cancel _ _)⟩, z.2)
  have hκ : Continuous fun p : ExtSimplex 1 × Z => κ p.1 p.2 := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_snd)
    have h1 : Continuous fun p : ExtSimplex 1 × Z => (w p.1 : ℝ) :=
      continuous_subtype_val.comp (hw.comp continuous_fst)
    have h2 : Continuous fun p : ExtSimplex 1 × Z => p.2.1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact ((continuous_const.sub h1).smul h2).add (h1.smul continuous_const)
  let Φ : ExtSimplex 1 × TotalSpace W (Trivial Z W) → TotalSpace F E := fun p =>
    Φ₀ ⟨κ p.1 p.2.proj, p.2.snd⟩
  have hΦ : IsFibrewiseIso Φ := by
    refine ⟨?_, fun s z => σ.base (G (κ s z)),
      fun s z => (L (G (κ s z))).symm.trans (σ.triv (G (κ s z))),
      σ.continuous_base.comp (G.continuous.comp hκ), fun _ => rfl⟩
    have hp := (Trivial.homeomorphProd Z W).continuous.comp (continuous_snd (X := ExtSimplex 1))
    exact hΦ₀.comp ((Trivial.homeomorphProd Z W).symm.continuous.comp
      ((hκ.comp (continuous_fst.prodMk (continuous_fst.comp hp))).prodMk (continuous_snd.comp hp)))
  let cc : Fin 2 → Fin 1 := fun _ => 0
  let P := (q.spatial cc).postcomp Φ hΦ
  have hface : ∀ (v : Fin 2) β, (P.spatial fun _ : Fin 1 => v).1.2 β =
      GraphInf.post (fun p => Φ (ExtSimplex.map (fun _ : Fin 1 => v) p.1, p.2)) '' q.1.2 β := by
    intro v β
    rw [StableStrTuple.postcomp_spatial, ← StableStrTuple.spatial_comp,
      show (cc ∘ fun _ : Fin 1 => v) = id from funext fun _ => Subsingleton.elim (α := Fin 1) _ _,
      StableStrTuple.spatial_id]
    rfl
  have hmap : ∀ (v : Fin 2) (s : ExtSimplex 0),
      (ExtSimplex.map (fun _ : Fin 1 => v) s).1 1 = if v = 1 then 1 else 0 := by
    intro v s
    have hs : s.1 0 = 1 := congrFun (congrArg Subtype.val (eq_vertex₀ s)) 0
    fin_cases v <;> simp [ExtSimplex.map, ExtSimplex.pushforward, hs]
  refine ⟨m, P, ?_, fun β z hz => ?_, ?_, fun β => ?_⟩
  · show (fun i => (σ.I i).spatial cc) = fun i => (o.1.1 i).spatial cc
    rw [hσI]
  · obtain ⟨y, ⟨⟨v, hv⟩, -⟩, rfl⟩ := hz
    refine ⟨((v.1.1.toInf, (extendZero R v.1.2.1, v.1.2.2)), σ.total v), hσG ▸ ⟨v, rfl⟩, ?_⟩
    exact congrArg (fun z : GraphInf W (Trivial Z W) n 0 => z.1.1) hv
  · have h0 : (fun p : ExtSimplex 0 × TotalSpace W (Trivial Z W) =>
        Φ (ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) p.1, p.2)) = fun p => Φ₀ p.2 := by
      funext p
      have hw0 : (w (ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) p.1) : ℝ) = 0 := by
        simp [w, hmap]
      show Φ₀ ⟨κ _ p.2.proj, p.2.snd⟩ = Φ₀ p.2
      have : κ (ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) p.1) p.2.proj = p.2.proj :=
        Prod.ext (Subtype.ext (by simp [κ, hw0])) rfl
      rw [this]
    simp only [hface, h0]
    rw [← Set.image_iUnion]
    have hU' : ⋃ β, q.1.2 β = τ.graphInf := by
      ext z
      simp [q, U]
    rw [hU', ← hσG]
    ext z
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, Prod.ext rfl (hback v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨v, rfl⟩, Prod.ext rfl (hback v)⟩
  · let g : W ≃ₗ[ℝ] W := ((L (G (c, β))).symm.trans (σ.triv (G (c, β)))).trans
      (φ (σ.base (G (c, β)))).symm
    have hfor : IsFibrewiseIso fun p : ExtSimplex 0 × TotalSpace W (Trivial Z W) =>
        (⟨PUnit.unit, g p.2.snd⟩ : TotalSpace W (Trivial PUnit W)) :=
      ⟨(Trivial.homeomorphProd PUnit W).symm.continuous.comp (continuous_const.prodMk
          (g.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp
            ((Trivial.homeomorphProd Z W).continuous.comp continuous_snd)))),
        fun _ _ => PUnit.unit, fun _ _ => g, continuous_const, fun _ => rfl⟩
    let q₁ : StableStrTuple W (Trivial Z W) n n 1 (fun _ => 0) 0 :=
      ⟨(σ.I, fun _ => q.1.2 β), ⟨R, fun _ => ⟨τ' β, hτI β, hτG β⟩⟩, Subsingleton.pairwise⟩
    refine ⟨σ.base (G (c, β)), q₁.postcomp _ hfor, hσI, ?_⟩
    rw [hface]
    refine Eq.trans ?_ (Set.image_image _ _ _).symm
    refine Set.image_congr fun z hz => ?_
    have hz' : z.2.proj.2 = β := hz.2
    have hw1 : (w (ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) z.1.1.2.2) : ℝ) = 1 := by
      simp [w, hmap]
    have hk : κ (ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) z.1.1.2.2) z.2.proj = (c, β) :=
      Prod.ext (Subtype.ext (by simp [κ, hw1])) hz'
    refine Prod.ext rfl ?_
    show Φ₀ ⟨κ _ z.2.proj, z.2.snd⟩ =
      TotalSpace.mk' F (σ.base (G (c, β))) (φ _ (g z.2.snd))
    rw [hk]
    simp [Φ₀, g]

end CobordismSingularities.Structured.Objects
