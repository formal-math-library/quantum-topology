/-
Disks detect invertibility of transformations of homology theories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.CollarTracks
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Exhaustion
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.OverObject
import Canon.Lemmas.StratifiedFactorization.MfldSymmetricMonoidal
import Canon.Lemmas.Topology.Conical.CylinderPullback
import Canon.Lemmas.Topology.Conical.Generation.Cover

/-!
# Disks detect invertibility

A transformation of excisive continuous functors on second countable `B`-manifolds that is
invertible at the disks is invertible at every vertex: a manifold is glued from basics along
collars and increasing unions, and a vertex is a finite family of manifolds.

## Main results

* `BManifold.exists_isCollarGluing_lift`: a gluing of the image of an embedding is one of the
  source.
* `BManifold.isEquivalenceEdge_track_of_disks`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set
open OpenPartialHomeomorph (univUnitBall contDiff_univUnitBall univUnitBall_apply)
open Topology.Conical (univUnitBall_mem_Ioo univUnitBall_symm_apply_of_mem)

noncomputable section

/-- The standard map of the line to `(-1, 1)` has positive derivative. -/
theorem deriv_univUnitBall_pos (t : ℝ) : 0 < deriv (fun s : ℝ => (univUnitBall s : ℝ)) t := by
  have hs : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h : HasDerivAt (fun s : ℝ => (univUnitBall s : ℝ))
      ((1 + t ^ 2)⁻¹ / √(1 + t ^ 2)) t := by
    refine (((hasDerivAt_id' t).div (((hasDerivAt_pow 2 t).const_add 1).sqrt hs.ne')
      (Real.sqrt_pos.2 hs).ne').congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · simp [univUnitBall_apply, div_eq_inv_mul, Real.norm_eq_abs]
    · have h2 := Real.sq_sqrt hs.le
      field_simp
      rw [h2]
      ring
  rw [h.deriv]
  positivity

/-- The standard map of the line to `(-1, 1)` is an isomorphism of orders. -/
theorem exists_orderIso_univUnitBall :
    ∃ ψ : ℝ ≃o Ioo (-1 : ℝ) 1, ∀ t, (ψ t : ℝ) = univUnitBall t := by
  have hm : StrictMono fun s : ℝ => (univUnitBall s : ℝ) :=
    strictMono_of_deriv_pos deriv_univUnitBall_pos
  let g : ℝ → Ioo (-1 : ℝ) 1 := fun s => ⟨univUnitBall s, univUnitBall_mem_Ioo s⟩
  exact ⟨StrictMono.orderIsoOfSurjective g hm fun u =>
    ⟨univUnitBall.symm u.1, Subtype.ext (univUnitBall_symm_apply_of_mem u.2)⟩, fun _ => rfl⟩

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

section

variable (N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)

/-- A function on the member is one on the points. -/
theorem exists_continuousMap_points (g : C((memberSpace N).space.carrier, ℝ)) :
    ∃ f : C(Points N, ℝ), ∀ x, f ⟨onlyMember N, x⟩ = g x :=
  let g' : ∀ i, C(((familyOf N.1).mem i).space.carrier, ℝ) := fun i =>
    (eq_onlyMember N i).symm ▸ g
  ⟨⟨fun p => g' p.1 p.2, continuous_sigma fun i => (g' i).continuous⟩, fun _ => rfl⟩

/-- A manifold is a family of disks if every `B`-manifold on its singular manifold is a disk. -/
theorem mem_disk_of_space
    (h : ∀ X : BManifold B, X.space = (memberSpace N).space → X ∈ IsDisk B) :
    N.1 ∈ (Disk B P).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff _).2 fun m hm => h _ ?_
  obtain ⟨i, rfl, -⟩ := SnglrFam.existsUnique_markAt (isOverPt_base (forgetOn B P) N.2) m
    (hm.trans N.1.map_id_base)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (congrArg snglrNerve.space (((N.1.over _ _ hm).trans
    (theMember_comp (forgetOn B P) N).symm).trans (forget_theMember N)) :)

/-- A manifold whose member is a basic is a family of disks. -/
theorem mem_disk_of_isBasic (h : (memberSpace N).space.IsBasic) :
    N.1 ∈ (Disk B P).obj (op ⦋0⦌) :=
  mem_disk_of_space N fun X hX => ⟨PUnit, inferInstance, fun _ => Snglr.of X.space,
    fun _ => 𝟙 _, fun _ => hX.symm ▸ h, fun i j hij => absurd (Subsingleton.elim i j) hij,
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨⟩, x, rfl⟩⟩

/-- A manifold without points is a family of disks. -/
theorem mem_disk_of_isEmpty (h : IsEmpty (memberSpace N).space.carrier) :
    N.1 ∈ (Disk B P).obj (op ⦋0⦌) :=
  mem_disk_of_space N fun _ hX => ⟨PEmpty, inferInstance, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, fun i => i.elim, eq_univ_of_forall fun x => (hX ▸ h : IsEmpty _).elim x⟩

end

variable {M N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}

/-- A gluing along a collar of the image of an embedding is a collar-gluing of the source. -/
theorem exists_isCollarGluing_lift (a : memberSpace N ⟶ memberSpace M)
    {f : (memberSpace M).space.carrier → ℝ}
    (hf : ContinuousOn f (range fun y => a.1 (0, y)))
    (hf' : MapsTo f (range fun y => a.1 (0, y)) (Icc (-1) 1))
    {X₀ : ConicallySmoothStratifiedSpace} {κ : ℝ × X₀.carrier → (memberSpace M).space.carrier}
    (hκ : IsOpenCylinderEmbedding κ)
    (hrange : range κ = (range fun y => a.1 (0, y)) ∩ f ⁻¹' Ioo (-1) 1)
    (hval : ∀ t x, f (κ (t, x)) = univUnitBall t) :
    ∃ g : C(Points N, ℝ), IsCollarGluing N g ∧
      ∀ x, g ⟨onlyMember N, x⟩ = f (a.1 (0, x)) := by
  have ha := (a.2.isOpenEmbedding 0)
  obtain ⟨g, hg⟩ := exists_continuousMap_points N
    ⟨fun x => f (a.1 (0, x)), hf.comp_continuous ha.continuous fun x => mem_range_self x⟩
  obtain ⟨H, e, κ', he, hκ', hcomm⟩ := a.2.exists_cylinder_lift hκ
    (hrange.trans_subset inter_subset_left)
  obtain ⟨ψ, hψ⟩ := exists_orderIso_univUnitBall
  refine ⟨g, ⟨fun p => ?_, onlyMember N, H, κ', ψ, hκ', ?_, fun t => ?_, ?_, fun t x => ?_⟩, hg⟩
  · obtain ⟨x, rfl⟩ := exists_eq_point N p
    rw [hg]
    exact hf' (mem_range_self x)
  · simp only [hψ]
    exact contDiff_univUnitBall
  · simp only [hψ]
    exact deriv_univUnitBall_pos t
  · ext p
    obtain ⟨x, rfl⟩ := exists_eq_point N p
    rw [mem_preimage, hg]
    constructor
    · rintro ⟨⟨t, y⟩, hy⟩
      obtain rfl : κ' (t, y) = x := eq_of_heq (Sigma.mk.inj_iff.1 hy).2
      exact ((hrange ▸ ⟨_, (hcomm t y).symm⟩ : a.1 (0, κ' (t, y)) ∈
        (range fun y => a.1 (0, y)) ∩ f ⁻¹' Ioo (-1) 1)).2
    · intro hx
      obtain ⟨⟨t, y₀⟩, hy⟩ : a.1 (0, x) ∈ range κ := hrange ▸ ⟨mem_range_self x, hx⟩
      obtain ⟨y, rfl⟩ := he y₀
      exact ⟨(t, y), congrArg (Sigma.mk _) (ha.injective ((hcomm t y).trans hy))⟩
  · rw [hψ]
    exact (hg _).trans ((congrArg f (hcomm t x)).trans (hval t _))

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [hq : IsSymmetricMonoidal q]
  {F G : mfldTensor B P ⟶ V} {h : mfldTensor B P ⊗ Δ[1] ⟶ V}

variable (h) in
/-- The transformation is invertible at the manifolds embedded onto `U`. -/
def InvertibleOn (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)
    (U : Set (memberSpace M).space.carrier) : Prop :=
  ∀ (N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) (a : memberSpace N ⟶ memberSpace M),
    (range fun y => a.1 (0, y)) = U → IsEquivalenceEdge_o (Edge.mk' (track h N.1))

variable [IsManifoldProperty P]

/-- At a union of an increasing sequence on whose members it is invertible, a transformation of
continuous functors is invertible. -/
theorem InvertibleOn.sequential (hF : IsContinuous B q F) (hG : IsContinuous B q G)
    (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    {U : ℕ → Set (memberSpace M).space.carrier} (hU : Monotone U) (hUo : ∀ j, IsOpen (U j))
    (H : ∀ j, InvertibleOn h M (U j)) : InvertibleOn h M (⋃ j, U j) := by
  intro N a ha
  let α := fun y => a.1 (0, y)
  obtain ⟨d, hd, hdE⟩ := exists_exhaustionDiagram N (fun j => α ⁻¹' U j)
    (fun j => (hUo j).preimage (a.2.isOpenEmbedding 0).continuous)
    fun i j hij => preimage_mono (hU hij)
  have hmono : Monotone fun k : ℕ => overRange N (d.app _ (nerveEquiv.symm (ULift.up k))) :=
    fun i j hij => by
      simp only [hd]
      exact image_mono (preimage_mono (hU hij))
  have hcover : ⋃ k : ℕ, overRange N (d.app _ (nerveEquiv.symm (ULift.up k))) = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨x, rfl⟩ := exists_eq_point N p
    obtain ⟨j, hj⟩ := mem_iUnion.1 (ha ▸ mem_range_self x : α x ∈ ⋃ j, U j)
    exact mem_iUnion.2 ⟨j, (hd j).symm ▸ mem_image_of_mem _ hj⟩
  obtain ⟨k₀, x₀, hk₀, hx₀, hc₀⟩ := hF N d hmono hcover hdE
  obtain ⟨k₁, x₁, hk₁, hx₁, hc₁⟩ := hG N d hmono hcover hdE
  let c := (d ▷ Δ[1]) ≫ altSliceOver.cocone N ≫ (underlying (mfldTensor.proj B P)).ι
  refine isEquivalenceEdge_track_of_isColimitCocone hb c ?_
    ((vertex_mem_fibre_iff _ _ _).1 N.2) ?_ hc₀ hc₁ ?_ ?_ ?_ ?_ fun v => ?_
  · have hu : (underlying (mfldTensor.proj B P)).ι ≫ mfldTensor.proj B P =
        SSet.const (NFin.pt.{1} 1) := fibre_ι_comp _ _
    rw [Category.assoc, Category.assoc, hu, comp_const, comp_const]
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, altSliceOver.ι₁_cocone, const_comp, comp_const]
    rfl
  · rw [hk₀, h₀]
    simp only [c, Category.assoc]
  · rw [hk₁, h₁]
    simp only [c, Category.assoc]
  · rw [h₀]; exact hx₀
  · rw [h₁]; exact hx₁
  · obtain ⟨⟨k⟩, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨N', a', hN', ha'⟩ := exists_hom_of_overObject N (d.app _ (nerveEquiv.symm (ULift.up k)))
    refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) ?_)
      (H k N' (a' ≫ a) ?_)
    · rw [hN', ι₀_comp_assoc, ← Category.assoc ι₀, altSliceOver.ι₀_cocone]
      rfl
    · have e := sigma_mk_injective.image_injective (ha'.symm.trans (hd k))
      refine ((range_comp α fun y => a'.1 (0, y)).trans (congrArg (α '' ·) e)).trans ?_
      rw [image_preimage_eq_inter_range, inter_eq_left]
      exact ha ▸ subset_iUnion U k

variable [Quasicategory snglrNerve] [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]

/-- At a gluing along a collar of three sets on which it is invertible, a transformation of
excisive functors is invertible. -/
theorem InvertibleOn.glue (hF : IsExcisive B q F) (hG : IsExcisive B q G)
    (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    {U : Set (memberSpace M).space.carrier}
    {f : (memberSpace M).space.carrier → ℝ} (hf : ContinuousOn f U)
    (hf' : MapsTo f U (Icc (-1) 1))
    {X₀ : ConicallySmoothStratifiedSpace} {κ : ℝ × X₀.carrier → (memberSpace M).space.carrier}
    (hκ : IsOpenCylinderEmbedding κ) (hrange : range κ = U ∩ f ⁻¹' Ioo (-1) 1)
    (hval : ∀ t x, f (κ (t, x)) = univUnitBall t)
    (Hl : InvertibleOn h M (U ∩ f ⁻¹' Ico (-1) 1)) (Hr : InvertibleOn h M (U ∩ f ⁻¹' Ioc (-1) 1))
    (Hm : InvertibleOn h M (U ∩ f ⁻¹' Ioo (-1) 1)) : InvertibleOn h M U := by
  rintro N a rfl
  obtain ⟨g, hg, hga⟩ := exists_isCollarGluing_lift a hf hf' hκ hrange hval
  obtain ⟨T, d, hd⟩ := exists_isCollarAlgebra N g hg
  refine isEquivalenceEdge_track_of_isCollarGluing hF hG h₀ h₁ hb hg hd fun {S} hS hS3 => ?_
  obtain ⟨N', a', hN', ha'⟩ :=
    exists_hom_of_overObject N (d.app _ (nerveEquiv.symm (discOf hS)))
  have hH : InvertibleOn h M ((range fun y => a.1 (0, y)) ∩ f ⁻¹' S) := by
    rcases hS3 with rfl | rfl | rfl
    exacts [Hl, Hr, Hm]
  refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) ?_)
    (hH N' (a' ≫ a) ?_)
  · rw [hN']
    exact congrArg (fun φ : nerve (FactorizationHomology.IntervalOp.Disc.{0} (Icc (-1 : ℝ) 1)) ⟶
      mfldTensor B P => φ.app (op ⦋0⦌) (nerveEquiv.symm (discOf hS))) hd.2.2.1
  · have hS' : overRange N (d.app _ (nerveEquiv.symm (discOf hS))) = g ⁻¹' S := hd.2.2.2.1 _
    have e : (range fun y => a'.1 (0, y)) = (fun x => f (a.1 (0, x))) ⁻¹' S := Set.ext fun x =>
      (sigma_mk_injective (i := onlyMember N)).mem_set_image.symm.trans
        ((Set.ext_iff.1 (ha'.symm.trans hS') _).trans
          (by rw [mem_preimage, mem_preimage, hga]))
    refine ((range_comp (fun y => a.1 (0, y)) fun y => a'.1 (0, y)).trans
      (congrArg _ e)).trans ?_
    exact (image_preimage_eq_range_inter (f := fun y => a.1 (0, y)) (t := f ⁻¹' S))

/-- A transformation of excisive continuous functors that is invertible at the disks is invertible
at every manifold. -/
theorem isEquivalenceEdge_track_underlying
    (hP : ∀ {X : Type} [TopologicalSpace X], P X → SecondCountableTopology X)
    (hF : IsExcisive B q F) (hG : IsExcisive B q G)
    (hFc : IsContinuous B q F) (hGc : IsContinuous B q G) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hb : h ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    (hdisk : ∀ x ∈ (Disk B P).obj (op ⦋0⦌), IsEquivalenceEdge_o (Edge.mk' (track h x))) :
    IsEquivalenceEdge_o (Edge.mk' (track h M.1)) := by
  have : SecondCountableTopology (memberSpace M).space.carrier := hP (property_mem M _)
  suffices H : ∀ U, (memberSpace M).space.IsGluedFromBasics U → InvertibleOn h M U from
    H _ (ConicallySmoothStratifiedSpace.IsGluedFromBasics.of_isOpen isOpen_univ) M (𝟙 _)
      (eq_univ_of_forall fun x => ⟨x, rfl⟩)
  intro U hU
  induction hU with
  | chart hφ => exact fun N a ha => hdisk _ (mem_disk_of_isBasic N (a.2.isBasic_of_range_eq hφ ha))
  | empty =>
    exact fun N a ha => hdisk _ (mem_disk_of_isEmpty N
      ⟨fun x => (ha ▸ mem_range_self x : a.1 (0, x) ∈ (∅ : Set _))⟩)
  | glue _ f hf hf' X₀ κ hκ hr hv _ _ _ Hl Hr Hm =>
    exact .glue hF hG h₀ h₁ hb hf hf' hκ hr hv Hl Hr Hm
  | sequential U hU h' H => exact .sequential hFc hGc h₀ h₁ hb hU (fun j => (h' j).isOpen) H

/-- A transformation of excisive continuous functors that is invertible at the disks is invertible
at every vertex. -/
theorem isEquivalenceEdge_track_of_disks
    (hP : ∀ {X : Type} [TopologicalSpace X], P X → SecondCountableTopology X)
    (hF : IsExcisive B q F) (hG : IsExcisive B q G)
    (hFc : IsContinuous B q F) (hGc : IsContinuous B q G) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hb : h ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    (hdisk : ∀ x ∈ (Disk B P).obj (op ⦋0⦌), IsEquivalenceEdge_o (Edge.mk' (track h x)))
    (v : (mfldTensor B P) _⦋0⦌) : IsEquivalenceEdge_o (Edge.mk' (track h v)) := by
  let n := (familyOf v).card
  have hv : (mfldTensor.proj B P).app _ v = NFin.pt n := ComposableArrows.ext₀ rfl
  refine isEquivalenceEdge_track_of_forall_rho hb v hv fun i => ?_
  obtain ⟨e, he₁, he, hcc⟩ := (isCoCartesianFibration_mfldTensor B P).2 v (NFin.rho n i).edge
    ((NFin.rho n i).src_eq.trans hv.symm)
  let N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌ := ⟨(mfldTensor B P).δ 0 e,
    (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply (mfldTensor.proj B P) 0 e).trans
      ((congrArg (NFin.{1}.δ 0) he).trans (NFin.rho n i).tgt_eq))⟩
  exact ⟨e, he₁, he, h₀.symm ▸ hF.1.2 _ hcc, h₁.symm ▸ hG.1.2 _ hcc,
    isEquivalenceEdge_track_underlying (M := N) hP hF hG hFc hGc h₀ h₁ hb hdisk⟩

end BManifold

end
