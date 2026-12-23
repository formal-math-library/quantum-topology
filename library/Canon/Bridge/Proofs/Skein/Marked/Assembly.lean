/-
The reduced skein algebras from a correspondence of the classes of links.
-/
import Canon.Skein.ReducedSkein
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced

/-!
# The two reduced skein algebras

An isomorphism of the monoid of classes of links of a marked surface, the second factor of a
product lying above, with the monoid of classes of stated tangles whose ends lie on marked
boundary components, read in the same order, carries the one skein algebra onto the other when it
respects the relations of the bracket both ways, and the one reduced algebra onto the other when
it also respects the links with an arc parallel to the boundary.

## Main definitions and results

* `Skein.MarkedBridge.tangleSkein`, `Skein.MarkedBridge.linkSkein`: the class in the other skein
  algebra of a class of links, and conversely.
* `Skein.MarkedBridge.nonempty_reducedAlgEquiv`: the reduced algebras are isomorphic.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}
  (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (R : Type*) [CommRing R] (A : Rˣ)
  (e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ)

/-- The class in the skein algebra of tangles of a class of links. -/
def tangleSkein : MarkedLinkClass (𝓡∂ 2) B →* S.MarkedSkeinAlgebra R A :=
  (RingQuot.mkAlgHom R (S.skeinRelation R A)).toMonoidHom.comp
    ((MonoidAlgebra.of R (S.linkClasses)ᵐᵒᵖ).comp e.toMonoidHom)

/-- The class in the skein algebra of links of a class of tangles. -/
def linkSkein : (S.linkClasses)ᵐᵒᵖ →* MarkedSkeinModule o B R A where
  toFun q := Submodule.Quotient.mk (Finsupp.single (e.symm q) 1)
  map_one' := by rw [map_one]; rfl
  map_mul' q q' := by
    rw [map_mul]
    refine ((RelatorAlgebra.mk_single_mul_mk_single _
      (mapDomain_mul_left_mem_span_markedSkeinRelators o B R A)
      (mapDomain_mul_right_mem_span_markedSkeinRelators o B R A) _ _ 1 1).trans ?_).symm
    rw [mul_one]

/-- The class of a link goes to the class of its tangles. -/
theorem linkSkein_apply (L : MarkedLink (𝓡∂ 2) B) :
    linkSkein o R A e (e (MarkedLinkClass.mk L)) = MarkedSkeinModule.mk o R A L := by
  show Submodule.Quotient.mk (Finsupp.single (e.symm (e (MarkedLinkClass.mk L))) 1) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- **The two reduced skein algebras are isomorphic**, when the correspondence of classes
respects crossings, trivial components and arcs parallel to the boundary both ways. -/
theorem nonempty_reducedAlgEquiv
    (htriple : ∀ Lp L0 Li : MarkedLink (𝓡∂ 2) B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      tangleSkein R A e (MarkedLinkClass.mk Lp) =
        (A : R) • tangleSkein R A e (MarkedLinkClass.mk L0) +
          (↑A⁻¹ : R) • tangleSkein R A e (MarkedLinkClass.mk Li))
    (hunion : ∀ L L' : MarkedLink (𝓡∂ 2) B, MarkedLink.IsTrivialUnion o L L' →
      tangleSkein R A e (MarkedLinkClass.mk L') =
        -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • tangleSkein R A e (MarkedLinkClass.mk L))
    (htriple' : ∀ a b, S.skeinRelation R A a b →
      MonoidAlgebra.lift R (MarkedSkeinModule o B R A) _ (linkSkein o R A e) a =
        MonoidAlgebra.lift R (MarkedSkeinModule o B R A) _ (linkSkein o R A e) b)
    (hparallel : ∀ L : MarkedLink (𝓡∂ 2) B, L.HasBoundaryParallelArc →
      S.toReducedSkeinAlgebra R A (tangleSkein R A e (MarkedLinkClass.mk L)) = 0)
    (hparallel' : ∀ (α : Canon.Skein.StatedTangle S.punctured) (h : S.IsLink α),
      S.HasBoundaryParallelArc α →
        linkSkein o R A e
            (.op ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, h, rfl⟩⟩) ∈
          boundaryParallelSubmodule o B R A) :
    Nonempty (ReducedSkeinAlgebra o B R A ≃ₐ[R] S.ReducedSkeinAlgebra R A) := by
  -- from the links to the tangles
  let lin : MarkedSkeinModule o B R A →ₗ[R] S.MarkedSkeinAlgebra R A :=
    Submodule.liftQ _ (Finsupp.linearCombination R (tangleSkein R A e)) (Submodule.span_le.2 (by
      rintro _ (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
      · simp [htriple Lp L0 Li h]
      · simp [hunion L L' h, sq, add_smul]))
  have hlin : ∀ L, lin (MarkedSkeinModule.mk o R A L) = tangleSkein R A e (MarkedLinkClass.mk L) :=
    fun L => (Finsupp.linearCombination_single R (v := tangleSkein R A e) 1 _).trans (one_smul R _)
  have hone : lin 1 = 1 := by
    rw [MarkedSkeinModule.one_eq_mk, hlin]
    exact map_one (tangleSkein R A e)
  have hmul : ∀ x y, lin (x * y) = lin x * lin y := by
    intro x y
    induction (MarkedSkeinModule.span_range_mk (B := B) o R A ▸ Submodule.mem_top :
        x ∈ Submodule.span R (range (MarkedSkeinModule.mk o R A))) using
        Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, rfl⟩ := hx
      induction (MarkedSkeinModule.span_range_mk (B := B) o R A ▸ Submodule.mem_top :
          y ∈ Submodule.span R (range (MarkedSkeinModule.mk o R A))) using
          Submodule.span_induction with
      | mem y hy =>
        obtain ⟨L', rfl⟩ := hy
        rw [MarkedSkeinModule.mk_mul_mk, hlin, hlin, hlin, ← map_mul]
        rfl
      | zero => simp
      | add y y' _ _ ih ih' => rw [mul_add, map_add, ih, ih', map_add, mul_add]
      | smul r y _ ih => rw [mul_smul_comm, map_smul, ih, map_smul, mul_smul_comm]
    | zero => simp
    | add x x' _ _ ih ih' => rw [add_mul, map_add, ih, ih', map_add, add_mul]
    | smul r x _ ih => rw [smul_mul_assoc, map_smul, ih, map_smul, smul_mul_assoc]
  let toT : MarkedSkeinModule o B R A →ₐ[R] S.MarkedSkeinAlgebra R A :=
    AlgHom.ofLinearMap lin hone hmul
  -- from the tangles to the links
  let toL : S.MarkedSkeinAlgebra R A →ₐ[R] MarkedSkeinModule o B R A :=
    RingQuot.liftAlgHom R
      ⟨MonoidAlgebra.lift R _ _ (linkSkein o R A e), fun a b h => htriple' a b h⟩
  have hTL : ∀ L, toT (MarkedSkeinModule.mk o R A L) = tangleSkein R A e (MarkedLinkClass.mk L) :=
    hlin
  have hLT : ∀ q, toL (RingQuot.mkAlgHom R (S.skeinRelation R A) (MonoidAlgebra.single q 1)) =
      linkSkein o R A e q := fun q =>
    ((RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (MonoidAlgebra.lift_single _ _ _)).trans
      (one_smul R _)
  -- the reduced algebras
  have hToT : ∀ x ∈ boundaryParallelIdeal o B R A, S.toReducedSkeinAlgebra R A (toT x) = 0 := by
    intro x hx
    have hx' : x ∈ Submodule.span R {x | ∃ L : MarkedLink (𝓡∂ 2) B, L.HasBoundaryParallelArc ∧
        x = MarkedSkeinModule.mk o R A L} := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx => obtain ⟨L, hL, rfl⟩ := hx; rw [hTL]; exact hparallel L hL
    | zero => simp
    | add x y _ _ ih ih' => rw [map_add, map_add, ih, ih', add_zero]
    | smul r x _ ih => rw [map_smul, map_smul, ih, smul_zero]
  let f : ReducedSkeinAlgebra o B R A →ₐ[R] S.ReducedSkeinAlgebra R A :=
    Ideal.Quotient.liftₐ _ ((S.toReducedSkeinAlgebra R A).comp toT) hToT
  have hg : ∀ a b, S.reducedRelation R A a b →
      ((ReducedSkeinAlgebra.proj o B R A).comp toL) a =
        ((ReducedSkeinAlgebra.proj o B R A).comp toL) b := by
    rintro _ _ ⟨α, h, hp, rfl, rfl⟩
    rw [map_zero, AlgHom.comp_apply, show toL (MarkedSurface.MarkedSkeinAlgebra.mk R A α h) =
      linkSkein o R A e (.op ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, h, rfl⟩⟩) from hLT _]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hparallel' α h hp)
  let g : S.ReducedSkeinAlgebra R A →ₐ[R] ReducedSkeinAlgebra o B R A :=
    RingQuot.liftAlgHom R ⟨(ReducedSkeinAlgebra.proj o B R A).comp toL, fun a b h => hg a b h⟩
  have hf : ∀ x, f (ReducedSkeinAlgebra.proj o B R A x) = S.toReducedSkeinAlgebra R A (toT x) :=
    fun x => rfl
  have hg' : ∀ x, g (S.toReducedSkeinAlgebra R A x) = ReducedSkeinAlgebra.proj o B R A (toL x) :=
    fun x => RingQuot.liftAlgHom_mkAlgHom_apply R _ _ x
  have hLT' : toL.comp toT = AlgHom.id R _ := by
    refine AlgHom.toLinearMap_injective (LinearMap.ext_on
      (MarkedSkeinModule.span_range_mk o R A) ?_)
    rintro _ ⟨L, rfl⟩
    show toL (toT (MarkedSkeinModule.mk o R A L)) = MarkedSkeinModule.mk o R A L
    rw [hTL]
    exact (hLT _).trans (linkSkein_apply o R A e L)
  have hTL' : toT.comp toL = AlgHom.id R _ := by
    refine RingQuot.ringQuot_ext' R _ _ (MonoidAlgebra.algHom_ext (fun q => ?_)
      (AlgHom.ext fun r => (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm))
    show toT (toL (RingQuot.mkAlgHom R (S.skeinRelation R A) (MonoidAlgebra.single q 1))) = _
    rw [hLT]
    obtain ⟨L, hL⟩ := MarkedLinkClass.mk_surjective (e.symm q)
    rw [show q = e (MarkedLinkClass.mk L) by rw [hL, MulEquiv.apply_symm_apply], linkSkein_apply,
      hTL]
    rfl
  refine ⟨AlgEquiv.ofAlgHom f g ?_ (Ideal.Quotient.algHom_ext R ?_)⟩
  · refine RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun x => ?_)
    show f (g (S.toReducedSkeinAlgebra R A x)) = S.toReducedSkeinAlgebra R A x
    rw [hg', hf]
    exact congrArg _ (AlgHom.congr_fun hTL' x)
  · refine AlgHom.ext fun x => ?_
    show g (f (ReducedSkeinAlgebra.proj o B R A x)) = ReducedSkeinAlgebra.proj o B R A x
    rw [hf, hg']
    exact congrArg _ (AlgHom.congr_fun hLT' x)

end Skein.MarkedBridge
