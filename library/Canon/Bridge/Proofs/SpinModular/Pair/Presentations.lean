import Canon.Bridge.Proofs.SpinModular.Link.WeightedValue
import Canon.Bridge.Proofs.SpinModular.Pair.Deletion
import Canon.Bridge.Proofs.SpinModular.Pair.DualReading
import Canon.Bridge.Proofs.SpinModular.Pair.Normalisation
import Canon.Bridge.Proofs.SpinModular.Pair.Parallels
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores

/-!
# Two surgery presentations of one manifold with loops give one value

In a modular category let two framed links in space be glued onto one manifold and let coloured
framed loops off either be read alike in the manifold. The duals of the first link with the second
present the sphere; the surgery formula evaluates this presentation beside small meridians of the
duals, the meridians are deleted, and so the normalised values with the links in the Kirby colour
agree.

## Main results

* `Canon.RibbonValue.kirbyValue_eq_of_gluings`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.RibbonValue

open Skein.RibbonLevel
open EmbeddedRibbonGraph (IsCarriedBy)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Framing numbers are read from the curve and the field of the component. -/
private theorem framingNumber_congr {A B : SpatialFramedLink} {i : Fin A.numComponents}
    {j : Fin B.numComponents} (hc : A.curve i = B.curve j) (hf : A.framing i = B.framing j) :
    A.framingNumber i = B.framingNumber j := by
  have hp : ∀ ε, A.pushOff i ε = B.pushOff j ε := fun ε => funext fun t => by
    show A.curve i t + ε • A.framing i t = B.curve j t + ε • B.framing j t
    rw [hc, hf]
  simp only [SpatialFramedLink.framingNumber, hp, hc]

/-- Loops beside nothing cover the loops. -/
private theorem image_loops {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (L : FramedLink (𝓡 3) E3) (c : Fin L.numComponents → C)
    (h : Disjoint L.image (emptyGraph C).1.image) :
    (withLoops (emptyGraph C) L c h).1.image = L.image := by
  have : (emptyGraph C).1.image = (∅ : Set E3) := eq_empty_of_forall_notMem fun x hx => by
    rcases hx with hx | hx <;> obtain ⟨e, -⟩ := mem_iUnion.1 hx
    · rcases e with e | e <;> exact e.elim0
    · exact e.elim0
  rw [image_withLoops, this, union_empty]

/-- Loops beside loops are carried into the sphere band by band. -/
private theorem isCarriedBy_loops {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A A' B B' : FramedLink (𝓡 3) E3} {f : E3 → SphereThree}
    (e₁ : Fin A.numComponents ≃ Fin A'.numComponents)
    (e₂ : Fin B.numComponents ≃ Fin B'.numComponents)
    (hA : ∀ i t, tangentMap (𝓡 3) (𝓡 3) f (A.band i t) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (A'.band (e₁ i) t))
    (hB : ∀ i t, tangentMap (𝓡 3) (𝓡 3) f (B.band i t) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (B'.band (e₂ i) t))
    {a : Fin A.numComponents → C} {a' : Fin A'.numComponents → C}
    {b : Fin B.numComponents → C} {b' : Fin B'.numComponents → C}
    (ha : ∀ i, a' (e₁ i) = a i) (hb : ∀ i, b' (e₂ i) = b i)
    {h₁ : Disjoint B.image (emptyGraph C).1.image}
    {h₂ : Disjoint A.image (withLoops (emptyGraph C) B b h₁).1.image}
    {h₁' : Disjoint B'.image (emptyGraph C).1.image}
    {h₂' : Disjoint A'.image (withLoops (emptyGraph C) B' b' h₁').1.image} :
    IsCarriedBy f (withLoops (withLoops (emptyGraph C) B b h₁) A a h₂).1
      (inSphere (withLoops (withLoops (emptyGraph C) B' b' h₁') A' a' h₂')) := by
  let E₂ : Fin (B.numComponents + 0) ≃ Fin (B'.numComponents + 0) := e₂
  have hz : Fin (0 + (0 + 0)) → False := fun i => (Fin.cast (by rfl : 0 + (0 + 0) = 0) i).elim0
  refine IsCarriedBy.of_tangentMap_eq
    (finSumFinEquiv.symm.trans ((e₁.sumCongr E₂).trans finSumFinEquiv)) (Equiv.refl _)
    (Equiv.refl _) (fun i => ?_) (fun i => (hz i).elim) (fun i => (hz i).elim) (fun i t => ?_)
    (fun i => (hz i).elim) fun i => (hz i).elim
  · change Fin (A.numComponents + (B.numComponents + 0)) at i
    induction i using Fin.addCases with
    | left j =>
      show Fin.append a' _ (finSumFinEquiv (Sum.map e₁ E₂
        (finSumFinEquiv.symm (Fin.castAdd _ j)))) = Fin.append a _ (Fin.castAdd _ j)
      rw [finSumFinEquiv_symm_apply_castAdd]
      exact (Fin.append_left a' _ (e₁ j)).trans ((ha j).trans (Fin.append_left a _ j).symm)
    | right i =>
      show Fin.append a' (Fin.append b' _) (finSumFinEquiv (Sum.map e₁ E₂
        (finSumFinEquiv.symm (Fin.natAdd _ i)))) = Fin.append a (Fin.append b _) (Fin.natAdd _ i)
      rw [finSumFinEquiv_symm_apply_natAdd]
      refine (Fin.append_right a' (Fin.append b' _) (E₂ i)).trans ?_
      exact (Fin.append_left b' _ (e₂ i)).trans ((hb i).trans
        ((Fin.append_left b _ i).symm.trans (Fin.append_right a (Fin.append b _) i).symm))
  · change Fin (A.numComponents + (B.numComponents + 0)) at i
    induction i using Fin.addCases with
    | left j =>
      show tangentMap _ _ f (Fin.append A.band _ (Fin.castAdd _ j) t) =
        tangentMap _ _ toSphereThree (Fin.append A'.band _ (finSumFinEquiv (Sum.map e₁ E₂
          (finSumFinEquiv.symm (Fin.castAdd _ j)))) t)
      rw [finSumFinEquiv_symm_apply_castAdd]
      exact (congrArg _ (congrFun (Fin.append_left A.band _ j) t)).trans ((hA j t).trans
        (congrArg _ (congrFun (Fin.append_left A'.band _ (e₁ j)).symm t)))
    | right i =>
      show tangentMap _ _ f (Fin.append A.band (Fin.append B.band _) (Fin.natAdd _ i) t) =
        tangentMap _ _ toSphereThree (Fin.append A'.band (Fin.append B'.band _)
          (finSumFinEquiv (Sum.map e₁ E₂ (finSumFinEquiv.symm (Fin.natAdd _ i)))) t)
      rw [finSumFinEquiv_symm_apply_natAdd]
      refine (congrArg _ (congrFun ((Fin.append_right A.band (Fin.append B.band _) i).trans
        (Fin.append_left B.band _ i)) t)).trans ((hB i t).trans ?_)
      exact (congrArg _ (congrFun ((Fin.append_right A'.band (Fin.append B'.band _) (E₂ i)).trans
        (Fin.append_left B'.band _ (e₂ i))) t)).symm

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C] [HasScalarEnd_o k (𝟙_ C)]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- The Kirby coloured union is summed over the colours of the first part. -/
private theorem kirbyValue_join (R : ClosedGraph C) (A B : SpatialFramedLink) (h : A.IsApart B)
    (hA : Disjoint A.toFramedLink.image R.1.image) (hB : Disjoint B.toFramedLink.image R.1.image) :
    kirbyValue k R (A.join B h) = ∑ c : Fin A.numComponents → SimpleClass C,
      (∏ i, qdim k (c i).rep) * kirbyValue k
        (withLoops R A.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ c) hA) B := by
  let e : Fin (A.join B h).toFramedLink.numComponents ≃
      Fin A.toFramedLink.numComponents ⊕ Fin B.toFramedLink.numComponents := finSumFinEquiv.symm
  have hb : ∀ i, (A.join B h).toFramedLink.band i =
      Sum.elim A.toFramedLink.band B.toFramedLink.band (e i) := fun i => by
    obtain ⟨i, rfl⟩ := e.symm.surjective i
    rw [e.apply_symm_apply]
    funext t
    rcases i with j | j
    · show (⟨(A.join B h).curve (Fin.castAdd _ j) t, (A.join B h).framing (Fin.castAdd _ j) t⟩ :
        TangentBundle (𝓡 3) E3) = ⟨A.curve j t, A.framing j t⟩
      exact congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E3))
        (congrFun (SpatialFramedLink.join_curve_left h j) t)
        (congrFun (SpatialFramedLink.join_framing_left h j) t)
    · show (⟨(A.join B h).curve (Fin.natAdd _ j) t, (A.join B h).framing (Fin.natAdd _ j) t⟩ :
        TangentBundle (𝓡 3) E3) = ⟨B.curve j t, B.framing j t⟩
      exact congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E3))
        (congrFun (SpatialFramedLink.join_curve_right h j) t)
        (congrFun (SpatialFramedLink.join_framing_right h j) t)
  refine Eq.trans ?_ (valueWithLoops_eq_sum e hb hA hB (fun s : SimpleClass C => s.rep)
    (fun _ s => qdim k s.rep) fun _ s => qdim k s.rep)
  refine congrArg (valueWithLoops k R (A.join B h).toFramedLink _) (funext fun i => ?_)
  cases e i <;> rfl

variable {M : ClosedOrientedManifold 3} {F F' : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
  {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M.carrier}
  {σ' : Fin F'.numComponents → ℝ × ℂ → M.carrier}

/-- The formula when the cores of the first gluing are off the second link. -/
private theorem kirbyValue_eq_of_cores
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing M.orientation τ' ψ' σ')
    (hcores : ∀ i t, ∃ x ∉ F'.toLink.image, ψ' (toSphereThree x) = σ i (t, 0))
    (K K' : SpatialFramedLink) (hK : Disjoint K.toFramedLink.image F.toFramedLink.image)
    (hK' : Disjoint K'.toFramedLink.image F'.toFramedLink.image)
    (e : Fin K.numComponents ≃ Fin K'.numComponents)
    (hread : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (K'.toFramedLink.band (e i) t) =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band i t))
    (col : Fin K.numComponents → C) (D : k) (hD : D * D = sphericalDim k C) :
    (D ^ (F.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) *
        kirbyValue k (withLoops (emptyGraph C) K.toFramedLink col (disjoint_emptyGraph _)) F =
      (D ^ (F'.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((F'.sigmaPos : ℤ) - F'.sigmaNeg) *
        kirbyValue k (withLoops (emptyGraph C) K'.toFramedLink (col ∘ e.symm)
          (disjoint_emptyGraph _)) F' := by
  classical
  obtain ⟨T, eT, τT, χ, σT, δ, δ₂, hδ, hδ₂, hτT, -, gT, hinl, hnum, hinr, -, hσr, hχ, hdet,
    sg, hsg⟩ := SpatialFramedLink.exists_dualPresentation hτ g hτ' g' hcores
  have hto := toSphereThree_injective
  have hcurveT : ∀ c u, T.curve c u = τT c (u, 0) := fun c u => (hτT.1.core c u).symm
  have hcurve : ∀ i t, T.curve (eT (.inl i)) t = F'.curve i t := fun i t => by
    rw [hcurveT, hinl, squeeze_zero, hτ'.1.core]
  have hoff : ∀ i t, K.curve i t ∉ F.toLink.image := fun i t hm =>
    disjoint_left.1 hK (K.toFramedLink.proj_band_mem_image i t)
      (F.toFramedLink_image_eq.symm ▸ hm)
  have hoff' : ∀ i t, K'.curve i t ∉ F'.toLink.image := fun i t hm =>
    disjoint_left.1 hK' (K'.toFramedLink.proj_band_mem_image i t)
      (F'.toFramedLink_image_eq.symm ▸ hm)
  -- the loops in the second reading avoid the presentation of the sphere
  have hK'T : ∀ i t, K'.curve i t ∉ T.toLink.image := fun i t hm => by
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨c, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨l | j, rfl⟩ := eT.surjective c
    · exact hoff' (e i) t (mem_iUnion.2 ⟨l, u, (hcurve l u).symm.trans hu⟩)
    · have h := hinr j (u, 0)
      rw [squeeze_zero, ← hcurveT, hu] at h
      exact g.core_notMem j u ⟨_, fun hm => hoff i t (hto.mem_set_image.1 hm),
        (congrArg Bundle.TotalSpace.proj (hread i t)).symm.trans h⟩
  -- tubes of the presentation missing the loops
  have hcoresT : tubeCores τT ⊆ K'.toFramedLink.imageᶜ := fun x hx hm => by
    obtain ⟨c, u, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, t, hi⟩ := FramedLink.mem_image.1 hm
    exact hK'T i t (mem_iUnion.2 ⟨c, u, (hcurveT c u).trans hi.symm⟩)
  obtain ⟨δ', hδ', hsmall⟩ := hτT.1.isTubeSystem.exists_shrink_subset
    K'.toFramedLink.isCompact_image.isClosed.isOpen_compl hcoresT
  let τ₁ : Fin T.numComponents → ℝ × ℂ → E3 := fun c q => τT c (q.1, squeeze δ' q.2)
  have hτ₁ : T.toLink.HasTubeFramings τ₁ T.framingNumber := hτT.shrink fun _ => hδ'
  let σ₁ : Fin T.numComponents → ℝ × ℂ → SphereThree := fun c q => σT c (q.1, squeeze δ' q.2)
  have G : IsSurgeryExchange (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (fun c q => toSphereThree (τ₁ c q)) σ₁ χ := gT.isSurgeryExchange.shrink hδ'
  let θ : Fin F.numComponents → ℝ × ℂ → E3 :=
    fun j q => τ j (q.1, squeeze δ (squeeze δ' q.2))
  have hθ : F.toLink.HasTubeFramings θ F.framingNumber :=
    (hτ.shrink fun _ => hδ).shrink fun _ => hδ'
  have hσ₁ : ∀ j, σ₁ (eT (.inr j)) = toSphereThree ∘ θ j := fun j => funext fun q => hσr j _
  have hreadT : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (χ ∘ toSphereThree)
      (K'.toFramedLink.band (e i) t) =
        tangentMap (𝓡 3) (𝓡 3) toSphereThree (K.toFramedLink.band i t) := fun i t =>
    tangentMap_reading g gT (fun q hq => (hχ q hq).2) (hK'T (e i) t) (hoff i t) (hread i t).symm
  have hθK : ∀ j q, θ j q ∉ K.toFramedLink.image := fun j q hq => by
    obtain ⟨i, t, hi⟩ := FramedLink.mem_image.1 hq
    by_cases hz : q.2 = 0
    · refine hoff i t (mem_iUnion.2 ⟨j, q.1, ?_⟩)
      show F.curve j q.1 = K.curve i t
      rw [← hθ.1.core, show (q.1, (0 : ℂ)) = q from Prod.ext rfl hz.symm]
      exact hi.symm
    · obtain ⟨z, hz⟩ := exists_mem_tube_of_exchange gT hτ₁.1 G (hσ₁ j) hz (hK'T (e i) t)
        ((congrArg Bundle.TotalSpace.proj (hreadT i t)).trans (congrArg toSphereThree hi))
      exact hsmall (eT (.inr j)) z (by
        show τ₁ (eT (.inr j)) z ∈ _
        rw [hz]
        exact K'.toFramedLink.proj_band_mem_image (e i) t)
  -- the presentation with the fields of the small tubes
  let Tv : SpatialFramedLink := ⟨T.toLink, Link.tubeVector τ₁, hτ₁.1.isFraming_tubeVector⟩
  have hTv : Tv.framingNumber = T.framingNumber := funext fun c =>
    SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ (hτ₁.hasPushOffLinking c)
  have hτTv : Tv.toLink.HasTubeFramings τT Tv.framingNumber := by rw [hTv]; exact hτT
  have hTvM : Tv.linkingMatrix = T.linkingMatrix := by
    funext c d
    simp only [SpatialFramedLink.linkingMatrix, hTv]
    rfl
  let P : SphereSurgery := ⟨Tv, τT, χ, σT, hτTv, gT⟩
  have hιinj : Function.Injective fun j => eT (.inr j) := eT.injective.comp Sum.inr_injective
  let m : SpatialFramedLink := meridians hτ₁.1 (fun j => eT (.inr j)) hιinj
  have hmT : ∀ j t, m.curve j t ∉ T.toLink.image := fun j t hm => by
    obtain ⟨c, u, hu⟩ := mem_iUnion.1 hm
    rw [← hτ₁.1.core] at hu
    exact Circle.coe_ne_zero _ (hτ₁.1.eq_imp _ _ _ _ hu).2.1.symm
  -- the graphs in the two readings
  let R : ClosedGraph C := withLoops (emptyGraph C) K.toFramedLink col (disjoint_emptyGraph _)
  let R' : ClosedGraph C := withLoops (emptyGraph C) K'.toFramedLink (col ∘ e.symm)
    (disjoint_emptyGraph _)
  have hRim : R.1.image = K.toFramedLink.image := image_loops _ _ _
  have hR'im : R'.1.image = K'.toFramedLink.image := image_loops _ _ _
  have hE' : R'.1.numEdges = 0 := rfl
  have hP' : R'.1.numCoupons = 0 := rfl
  have hτR' : ∀ c q, τ₁ c q ∉ R'.1.image := fun c q => hR'im.symm ▸ hsmall c q
  have hdm : Disjoint m.toFramedLink.image R'.1.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hτR' _ _ hx'
  have hθR : ∀ j q, θ j q ∉ R.1.image := fun j q => hRim.symm ▸ hθK j q
  have hθsys := hθ.1.isTubeSystem
  have hdp : Disjoint (parallels hθsys).image R.1.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hθR j _ hx'
  have hdT : Disjoint Tv.toFramedLink.image R'.1.image := by
    rw [hR'im, Tv.toFramedLink_image_eq]
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx'
    exact hK'T i t hx
  have hap : m.IsApart Tv := fun j c s t h => hmT j s (mem_iUnion.2 ⟨c, t, h.symm⟩)
  -- the surgery formula in each colouring of the meridians
  have hformula : ∀ c : Fin F.numComponents → SimpleClass C,
      kirbyValue k (withLoops R' m.toFramedLink ((fun s : SimpleClass C => s.rep) ∘ c) hdm) Tv =
        surgeryFactor k C Tv *
          value k (withLoops R (parallels hθsys) ((fun s : SimpleClass C => s.rep) ∘ c) hdp) := by
    intro c
    refine kirbyValue_eq_surgeryFactor_mul P _ _ rfl rfl ?_ ?_
    · show Disjoint Tv.toLink.image _
      rw [image_withLoops, disjoint_union_right, ← Tv.toFramedLink_image_eq]
      refine ⟨disjoint_left.2 fun x hx hx' => ?_, hdT⟩
      obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx'
      exact hmT j t (Tv.toFramedLink_image_eq ▸ hx)
    show IsCarriedBy (χ ∘ toSphereThree) _ _
    refine isCarriedBy_loops (A := m.toFramedLink) (A' := parallels hθsys)
      (B := K'.toFramedLink) (B' := K.toFramedLink) (f := χ ∘ toSphereThree)
      (a := (fun s : SimpleClass C => s.rep) ∘ c) (a' := (fun s : SimpleClass C => s.rep) ∘ c)
      (b := col ∘ e.symm) (b' := col) (Equiv.refl (Fin F.numComponents)) e.symm
      (fun j t => ?_) (fun l t => ?_) (fun _ => rfl) fun _ => rfl
    · refine Eq.trans (congrArg _ ?_) (tangentMap_meridian G (eT (.inr j)) (hσ₁ j)
        (fun q => (hτ₁.1.isTubeSystem.isLocalDiffeomorph _ q).mdifferentiableAt (by simp))
        (fun q => (hθsys.isLocalDiffeomorph j q).mdifferentiableAt (by simp)) t
        ((gT.exterior_localDiffeomorph _ fun hm =>
          hmT j t (hto.mem_set_image.1 hm)).mdifferentiableAt (by simp)))
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show fderiv ℝ (τ₁ (eT (.inr j))) _ _ = mfderiv _ _ (τ₁ (eT (.inr j))) _ _
      rw [mfderiv_eq_fderiv]
      rfl
    · obtain ⟨l, rfl⟩ := e.surjective l
      exact (hreadT l t).trans (congrArg (fun x => tangentMap (𝓡 3) (𝓡 3) toSphereThree
        (K.toFramedLink.band x t)) (e.symm_apply_apply l).symm)
  -- the duals are deleted with their meridians
  set U := m.join Tv hap
  let f : Fin F'.numComponents ↪ Fin U.numComponents :=
    ⟨fun l => Fin.natAdd m.numComponents (eT (.inl l)),
      (Fin.natAdd_injective _ _).comp (eT.injective.comp Sum.inl_injective)⟩
  let p : Fin F.numComponents ⊕ Fin F.numComponents ↪ Fin U.numComponents :=
    ⟨Sum.elim (fun j => Fin.natAdd m.numComponents (eT (.inr j)))
        (fun j => Fin.castAdd T.numComponents j), by
      refine ((Fin.natAdd_injective _ _).comp hιinj).sumElim (Fin.castAdd_injective _ _)
        fun j j' h => ?_
      have h' : m.numComponents + (eT (.inr j) : ℕ) = j' := congrArg Fin.val h
      have : (j' : ℕ) < m.numComponents := j'.isLt
      omega⟩
  have hbij : Bijective (Sum.elim f (finSumFinEquiv.symm.toEmbedding.trans p)) := by
    refine ⟨(f.injective.sumElim (finSumFinEquiv.symm.toEmbedding.trans p).injective
      fun l x h => ?_), fun i => ?_⟩
    · change Fin.natAdd m.numComponents (eT (.inl l)) = p (finSumFinEquiv.symm x) at h
      have key : ∀ y, Fin.natAdd m.numComponents (eT (.inl l)) ≠ p y := by
        rintro (j | j) h
        · exact Sum.inl_ne_inr (eT.injective (Fin.natAdd_injective _ _ h))
        · have h' : m.numComponents + (eT (.inl l) : ℕ) = j := congrArg Fin.val h
          have : (j : ℕ) < m.numComponents := j.isLt
          omega
      exact key _ h
    · change Fin (m.numComponents + T.numComponents) at i
      induction i using Fin.addCases with
      | left j => exact ⟨.inr (finSumFinEquiv (.inr j)),
          congrArg p (finSumFinEquiv.symm_apply_apply (.inr j))⟩
      | right c =>
        obtain ⟨l | j, rfl⟩ := eT.surjective c
        · exact ⟨.inl l, rfl⟩
        · exact ⟨.inr (finSumFinEquiv (.inl j)),
            congrArg p (finSumFinEquiv.symm_apply_apply (.inl j))⟩
  have hUd : Disjoint U.toFramedLink.image R'.1.image := by
    rw [U.toFramedLink_image_eq]
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    change Fin (m.numComponents + T.numComponents) at i
    induction i using Fin.addCases with
    | left j =>
      exact hτR' _ _ (show m.curve j t ∈ _ from
        (congrFun (SpatialFramedLink.join_curve_left hap j) t) ▸ hx')
    | right c =>
      refine disjoint_left.1 hdT ?_ hx'
      rw [Tv.toFramedLink_image_eq]
      exact mem_iUnion.2 ⟨c, t, (congrFun (SpatialFramedLink.join_curve_right hap c) t).symm⟩
  obtain ⟨hdf, -, hUsum⟩ := kirbyValue_eq_sum_select (k := k) R' U f
    (finSumFinEquiv.symm.toEmbedding.trans p) hbij hUd
  have hdel : kirbyValue k R' U =
      sphericalDim k C ^ F.numComponents * kirbyValue k R' (U.selectComponents f) := by
    refine hUsum.trans ?_
    rw [kirbyValue, valueWithLoops_of_disjoint hdf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine (congrArg (_ * ·) ?_).trans (mul_left_comm _ _ _)
    refine kirbyValue_eq_pow_mul_of_meridianPairs hτ₁.1 (fun j => eT (.inr j)) hιinj _ rfl rfl
      (fun j q hq => ?_) _ finSumFinEquiv (fun j t => ?_) (fun j t => ?_) (fun j t => ?_)
    · rw [image_withLoops, (U.selectComponents f).toFramedLink_image_eq] at hq
      rcases hq with hq | hq
      · obtain ⟨l, t, hl⟩ := mem_iUnion.1 hq
        have hl' : T.curve (eT (.inl l)) t = τ₁ (eT (.inr j)) q :=
          (congrFun (SpatialFramedLink.join_curve_right hap (eT (.inl l))) t).symm.trans hl
        rw [← hτ₁.1.core] at hl'
        exact Sum.inl_ne_inr (eT.injective (hτ₁.1.eq_imp _ _ _ _ hl').1)
      · exact hτR' _ _ hq
    · show U.curve (p (finSumFinEquiv.symm (finSumFinEquiv (.inl j)))) t = _
      rw [Equiv.symm_apply_apply]
      exact congrFun (SpatialFramedLink.join_curve_right hap (eT (.inr j))) t
    · show U.curve (p (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) t = _
      rw [Equiv.symm_apply_apply]
      exact congrFun (SpatialFramedLink.join_curve_left hap j) t
    · show U.framing (p (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) t = _
      rw [Equiv.symm_apply_apply]
      exact congrFun (SpatialFramedLink.join_framing_left hap j) t
  have hleft : kirbyValue k R' (U.selectComponents f) = kirbyValue k R' F' :=
    kirbyValue_congr_framingNumber R' _ F' (Equiv.refl _)
      (fun l t => (hcurve l t).symm.trans
        (congrFun (SpatialFramedLink.join_curve_right hap (eT (.inl l))) t).symm)
      fun l => ((hnum l).symm.trans (congrFun hTv _).symm).trans (framingNumber_congr
        (SpatialFramedLink.join_curve_right hap (eT (.inl l))).symm
        (SpatialFramedLink.join_framing_right hap (eT (.inl l))).symm)
  -- the parallels are the first link
  let Fv : SpatialFramedLink := ⟨F.toLink, Link.tubeVector θ, hθ.1.isFraming_tubeVector⟩
  have hright : valueWithLoops k R (parallels hθsys) (fun s : SimpleClass C => s.rep)
      (fun _ s => qdim k s.rep) = kirbyValue k R F := by
    refine (valueWithLoops_parallels hθsys R hθR Fv.toFramedLink (Equiv.refl _)
      (fun j t => ?_) (fun s : SimpleClass C => s.rep) fun s => qdim k s.rep).trans
      (kirbyValue_congr_framingNumber R Fv F (Equiv.refl _) (fun _ _ => rfl) fun j =>
        (SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking Fv j
          (hθ.hasPushOffLinking j)).symm)
    refine Bundle.TotalSpace.ext (hθ.1.core j t).symm (heq_of_eq ?_)
    show fderiv ℝ (θ j) (t, 0) (0, 1) = mfderiv _ _ (θ j) _ _
    rw [mfderiv_eq_fderiv]
    rfl
  have key : sphericalDim k C ^ F.numComponents * kirbyValue k R' F' =
      surgeryFactor k C Tv * kirbyValue k R F := by
    rw [← hleft, ← hdel, ← hright, kirbyValue_join R' m Tv hap hdm hdT,
      valueWithLoops_of_disjoint hdp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact (congrArg (_ * ·) (hformula c)).trans (mul_left_comm _ _ _)
  refine normalised_eq_of_dual (T := Tv) eT (hTvM.symm ▸ hdet) (fun i j => ?_) sg
    (fun i j => by rw [hTvM]; exact hsg i j) hD key
  rw [hTvM]
  rcases eq_or_ne i j with rfl | hij
  · simp [SpatialFramedLink.linkingMatrix, hnum]
  · simp [SpatialFramedLink.linkingMatrix, hij, Link.linkingNumber, Canon.linkingNumber,
      funext (hcurve i), funext (hcurve j)]

/-- **Pair invariance.** Two framed links glued onto one manifold, and coloured framed loops off
either that are read alike in it, have one normalised value. -/
theorem kirbyValue_eq_of_gluings
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing M.orientation τ' ψ' σ')
    (K K' : SpatialFramedLink) (hK : Disjoint K.toFramedLink.image F.toFramedLink.image)
    (hK' : Disjoint K'.toFramedLink.image F'.toFramedLink.image)
    (e : Fin K.numComponents ≃ Fin K'.numComponents)
    (hread : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (K'.toFramedLink.band (e i) t) =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band i t))
    (col : Fin K.numComponents → C) (D : k) (hD : D * D = sphericalDim k C) :
    (D ^ (F.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) *
        kirbyValue k (withLoops (emptyGraph C) K.toFramedLink col (disjoint_emptyGraph _)) F =
      (D ^ (F'.numComponents + 1))⁻¹ *
        (gaussSumInv k C / D) ^ ((F'.sigmaPos : ℤ) - F'.sigmaNeg) *
        kirbyValue k (withLoops (emptyGraph C) K'.toFramedLink (col ∘ e.symm)
          (disjoint_emptyGraph _)) F' := by
  obtain ⟨ψ₁, σ₁, g₁, hcores, hnear⟩ := exists_position g g' K.toFramedLink.isCompact_image
    (F.toFramedLink_image_eq ▸ hK)
  exact kirbyValue_eq_of_cores hτ g₁ hτ' g' hcores K K' hK hK' e (fun i t =>
    (hread i t).trans (tangentMap_congr_nhds
      (hnear _ (K.toFramedLink.proj_band_mem_image i t))).symm) col D hD

end Canon.RibbonValue

end
