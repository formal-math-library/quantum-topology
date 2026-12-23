/-
Homomorphisms of pinned groups that are onto.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.LanglandsSatake.Semisimple.SemisimpleQuotient

/-!
# Quotients of pinned groups

A homomorphism of pinned reductive groups that matches the simple roots is onto, if the characters
of the second group are a sublattice of those of the first. The functions on the second group are
then those functions on the first that are invariant under the part of the torus on which the
sublattice is trivial.

## Main result

* `HopfAlgebra.Pinning.injective_and_mem_range_iff`
-/

open CategoryTheory RootPairing Set
open scoped TensorProduct

noncomputable section

universe u v w

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- A vector of weight `χ` has the class of `χ` as weight for a subgroup of the torus. -/
theorem weightSpace_le_mapDomain {X Q : Type*} [AddCommGroup X] [AddCommGroup Q]
    (φ : A →ₐc[k] AddMonoidAlgebra k X) (π : X →+ Q) (M : FDComod k A) (χ : X) :
    weightSpace φ M χ ≤
      weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k π).comp φ) M (π χ) := fun v hv ↦ by
  have h := congrArg ((AddMonoidAlgebra.mapDomainBialgHom k π).toCoalgHom.toLinearMap.lTensor M)
    (mem_weightSpace.1 hv)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.lTensor_tmul] at h
  rw [mem_weightSpace]
  exact h.trans (congrArg (v ⊗ₜ[k] ·) (AddMonoidAlgebra.mapDomain_single ..))

/-- The action of a functional on a coefficient from the left. -/
theorem lid_rTensor_comul_coeffMap (N : FDComod k A) (ξ : N →ₗ[k] k) (ψ : A →ₗ[k] k) (v : N) :
    TensorProduct.lid k A (ψ.rTensor A (Coalgebra.comul (coeffMap N ξ v))) =
      coeffMap N (ξ ∘ₗ act ψ N) v := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ ↦ ?_)
  have h (t : A ⊗[k] A) : χ (TensorProduct.lid k A (ψ.rTensor A t)) =
      LinearMap.mul' k k (TensorProduct.map ψ χ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [map_sub, sub_eq_zero, h, ← apply_act, LinearMap.comp_apply, ← LinearMap.comp_apply (act ψ N),
    act_comp_act, apply_act]
  rfl

end FDComod

namespace HopfAlgebra.TriangularFrame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H' : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] {X X' : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup X'] [Module.Free ℤ X'] {ι ι' : Type v}
  {Y Y' : Type u} [AddCommGroup Y] [AddCommGroup Y'] {R : RootDatum ι X Y} {R' : RootDatum ι' X' Y'}
  {b : R.Base} {b' : R'.Base} {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {φ' : H' →ₐc[k] AddMonoidAlgebra k X'} (T : TriangularFrame φ b) (T' : TriangularFrame φ' b')

/-- A part of the torus on which the simple roots are trivial acts on a simple comodule by the
class of its highest weight. -/
theorem weightSpace_eq_top {Q : Type*} [AddCommGroup Q] (π : X →+ Q)
    (hπ : ∀ i : b.support, π (R.root i) = 0) {M : FDComod k H} [Simple M] {μ : X} {v : M}
    (hv : (T.weightRep M).IsSingular μ v) (hv0 : v ≠ 0) :
    FDComod.weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k π).comp φ) M (π μ) = ⊤ := by
  have htop : (T.weightRep M).lowerSpan v = ⊤ :=
    (((simple_iff_isSimple (F := T)).1 ‹Simple M›).eq_bot_or_eq_top _
      hv.isStable_lowerSpan).resolve_left fun h ↦
        hv0 ((Submodule.mem_bot k).1 (h ▸ (T.weightRep M).self_mem_lowerSpan v))
  refine top_le_iff.1 (htop ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨w, rfl⟩
  have h2 : π (b.rootSum w) = 0 := by
    induction w with
    | nil => simp
    | cons i w ih => rw [Base.rootSum_cons, map_add, hπ, ih, add_zero]
  have h1 := FDComod.weightSpace_le_mapDomain φ π M _ ((T.weightRep M).lowerVec_mem hv.mem w)
  rwa [map_sub, h2, sub_zero] at h1

variable {f : X' →+ X} (hf : Function.Injective f) (σ : b'.support ≃ b.support)
  (hcoroot : ∀ (i : b'.support) x, R.coroot' (σ i) (f x) = R'.coroot' i x) {Φ : H' →ₐc[k] H}
  (ht : ∀ a, φ (Φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (φ' a))
  (he : ∀ i a, PointDerivation.toForm k H (T.e (σ i)) (Φ a) =
    PointDerivation.toForm k H' (T'.e i) a)

include hf hcoroot ht he

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X]
  [Module.Free ℤ X'] in
/-- The map of groups is onto. -/
theorem injective_bialgHom : Function.Injective Φ := by
  have ht' (l : X →+ k) : PointDerivation.map Φ (torusLie φ l) = torusLie φ' (l.comp f) :=
    PointDerivation.ext fun a ↦ by
      refine (PointDerivation.toForm_map _ _ _).trans ?_
      rw [toForm_torusLie, ht, characterForm_mapDomainBialgHom]
      exact (toForm_torusLie _ _ _).symm
  have he' (i : b'.support) : PointDerivation.map Φ (T.e (σ i)) = T'.e i :=
    PointDerivation.ext fun a ↦ (PointDerivation.toForm_map _ _ _).trans (he i a)
  have hf' (i : b'.support) := T.map_f_eq T' f σ hcoroot Φ ht' he' i
  let v := Sum.elim (torusLie φ) (Sum.elim (T.e ∘ σ) (T.f ∘ σ))
  let v' := Sum.elim (fun l : X →+ k ↦ torusLie φ' (l.comp f)) (Sum.elim T'.e T'.f)
  have hv : ∀ s a, PointDerivation.toForm k H (v s) (Φ a) =
      PointDerivation.toForm k H' (v' s) a := by
    have h {ξ : PointDerivation k H} {η : PointDerivation k H'} (h : PointDerivation.map Φ ξ = η)
        (a : H') : PointDerivation.toForm k H ξ (Φ a) = PointDerivation.toForm k H' η a :=
      h ▸ (PointDerivation.toForm_map Φ ξ a).symm
    rintro (l | i | i) a
    exacts [h (ht' l) a, he i a, h (hf' i) a]
  have hv' : LieSubalgebra.lieSpan k (PointDerivation k H') (range v') = ⊤ := by
    have hs : Function.Surjective fun l : X →+ k ↦ l.comp f := fun l ↦
      (Module.Baer.of_divisible k).extension_property_addMonoidHom f hf l
    have h : range v' = range (Sum.elim (torusLie φ') (Sum.elim T'.e T'.f)) := by
      simp only [v', Set.Sum.elim_range]
      congr 1
      exact hs.range_comp (torusLie φ')
    rw [h, lieSpan_generators]
  refine (injective_iff_map_eq_zero Φ).2 fun a ha ↦
    eq_zero_of_forall_wordDistribution v' hv' fun w ↦ ?_
  rw [← wordDistribution_map v v' Φ hv, ha, map_zero]

/-- A simple comodule whose highest weight is a character of the second group comes from it. -/
theorem coeffSpan_le_range [Fintype ι] [R.IsReduced] [Fintype ι'] [R'.IsReduced] {M : FDComod k H}
    [Simple M] {μ : X'} {v : M} (hv : (T.weightRep M).IsSingular (f μ) v) (hv0 : v ≠ 0) :
    FDComod.coeffSpan M ≤ LinearMap.range (Φ : H' →ₗ[k] H) := by
  obtain ⟨N', hN', x, hx, hx0⟩ := exists_simple_of_dominant (F := T') (l := μ) fun i hi ↦ by
    rw [← hcoroot ⟨i, hi⟩]
    exact hv.coroot'_nonneg hv0 (σ ⟨i, hi⟩).2
  let N := FDComod.corestrictObj Φ.toCoalgHom N'
  have hN : Simple N := LanglandsSatake.simple_corestrictObj_of_injective Φ.toCoalgHom
    (T.injective_bialgHom T' hf σ hcoroot ht he) N'
  have hxN : (T.weightRep N).IsSingular (f μ) x := by
    refine ⟨?_, fun i ↦ ?_⟩
    · have h : φ.comp Φ = (AddMonoidAlgebra.mapDomainBialgHom k f).comp φ' := DFunLike.ext _ _ ht
      rw [weightRep_wt, LanglandsSatake.weightSpace_corestrictObj_comp, h]
      exact FDComod.weightSpace_le_mapDomain φ' f N' μ hx.mem
    · obtain ⟨i, rfl⟩ := σ.surjective i
      have h : PointDerivation.toForm k H (T.e (σ i)) ∘ₗ Φ.toCoalgHom.toLinearMap =
        PointDerivation.toForm k H' (T'.e i) := LinearMap.ext (he i)
      refine (LinearMap.congr_fun (FDComod.act_corestrictObj Φ.toCoalgHom
        (PointDerivation.toForm k H (T.e (σ i))) N') x).trans ?_
      rw [h]
      exact hx.e_eq_zero i
  obtain ⟨g⟩ := nonempty_iso_of_isSingular hv hv0 hxN hx0
  refine iSup_le fun ξ ↦ ?_
  rintro _ ⟨y, rfl⟩
  have h1 : FDComod.coeffMap M ξ y = FDComod.coeffMap N (ξ ∘ₗ FDComod.Hom.toLinearMap g.inv)
      (FDComod.Hom.toLinearMap g.hom y) := by
    rw [FDComod.coeffMap_comp, LinearMap.comp_assoc, ← FDComod.toLinearMap_comp, g.hom_inv_id,
      FDComod.toLinearMap_id, LinearMap.comp_id]
  have h2 (η : N →ₗ[k] k) (z : N) : FDComod.coeffMap N η z = Φ (FDComod.coeffMap N' η z) := by
    rw [FDComod.coeffMap_apply, FDComod.coeffMap_apply, show N.coact z =
      Φ.toCoalgHom.toLinearMap.lTensor N' (N'.coact z) from rfl]
    generalize N'.coact z = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp; rfl
    | add a c ha hc => simp only [map_add, ha, hc]
  exact ⟨_, (h1.trans (h2 _ _)).symm⟩

end HopfAlgebra.TriangularFrame

namespace HopfAlgebra.Pinning

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [ConnectedSpace (PrimeSpectrum H')]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
  {ι ι' : Type v} [Finite ι] [Finite ι'] {Y Y' : Type u} [AddCommGroup Y] [AddCommGroup Y']
  {R : RootDatum ι X Y} {R' : RootDatum ι' X' Y'} [R.IsReduced] [R'.IsReduced]
  {b : R.Base} {b' : R'.Base} {P : Pinning k H X} {P' : Pinning k H' X'}
  (hH : IsReductive k H) (hH' : IsReductive k H')
  (hb : P.HasBasedRootDatum R b) (hb' : P'.HasBasedRootDatum R' b')
  (f : X' →+ X) (σ : b'.support ≃ b.support)
  (hroot : ∀ i : b'.support, f (R'.root i) = R.root (σ i))
  (hcoroot : ∀ (i : b'.support) x, R.coroot' (σ i) (f x) = R'.coroot' i x)

include hH hH' hb hb' hroot hcoroot

variable {f} (hf : Function.Injective f) {Φ : H' →ₐc[k] H}
  (ht : ∀ a, P.torus (Φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P'.torus a))
  (he : ∀ (i : b'.support) a, PointDerivation.toForm k H (P.rootVector (R.root (σ i))) (Φ a) =
    PointDerivation.toForm k H' (P'.rootVector (R'.root i)) a)

include hf ht he

/-- **Quotients.** If the characters of the second group are a sublattice of those of the first,
the map of groups is onto: the functions on the second group are those on which the part of the
torus that is trivial on the sublattice acts trivially. -/
theorem injective_and_mem_range_iff : Function.Injective Φ ∧ ∀ a : H, a ∈ range Φ ↔
    TensorProduct.map ((AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' f.range)).comp
      P.torus : H →ₗ[k] AddMonoidAlgebra k (X ⧸ f.range)) LinearMap.id
        (Coalgebra.comul (R := k) a) = 1 ⊗ₜ[k] a := by
  classical
  have : Algebra.Smooth k H := hH.1
  have : Algebra.Smooth k H' := hH'.1
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  obtain ⟨ι₀, _, R₀, -, _, ⟨F₀⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨ι₀', _, R₀', -, _, ⟨F₀'⟩⟩ := hH'.exists_rootDecomposition P'.torus_surjective fun ξ hξ ↦
    hH'.mem_range_torusLieHom_of_forall_lie_eq_zero P'.torus_surjective P'.isMaximalTorus hξ
  obtain ⟨T, hTe, -⟩ := P.exists_triangularFrame_borel F₀ hb
  obtain ⟨T', hTe', -⟩ := P'.exists_triangularFrame_borel F₀' hb'
  have he' (i : b'.support) (a : H') : PointDerivation.toForm k H (T.e (σ i)) (Φ a) =
      PointDerivation.toForm k H' (T'.e i) a := by
    rw [hTe, hTe']
    exact he i a
  refine ⟨T.injective_bialgHom T' hf σ hcoroot ht he', fun a ↦ ⟨?_, fun ha ↦ ?_⟩⟩
  · rintro ⟨a, rfl⟩
    have h (z : AddMonoidAlgebra k X') : AddMonoidAlgebra.mapDomainBialgHom k
        (QuotientAddGroup.mk' f.range) (AddMonoidAlgebra.mapDomainBialgHom k f z) =
          algebraMap k _ (Coalgebra.counit z) := by
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single x r =>
        have h1 : ((f x : X) : X ⧸ f.range) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
        simp [h1]
    have h1 : ((AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' f.range)).comp
        P.torus : H →ₗ[k] AddMonoidAlgebra k (X ⧸ f.range)) ∘ₗ (Φ : H' →ₗ[k] H) =
          Algebra.linearMap k _ ∘ₗ Coalgebra.counit := LinearMap.ext fun c ↦ by
      refine (congrArg _ (ht c)).trans ((h _).trans ?_)
      rw [CoalgHomClass.counit_comp_apply]
      rfl
    have h2 := congrArg (TensorProduct.map (Algebra.linearMap k (AddMonoidAlgebra k (X ⧸ f.range)))
      (Φ : H' →ₗ[k] H)) (Coalgebra.rTensor_counit_comul (R := k) a)
    rw [LinearMap.rTensor, TensorProduct.map_map, ← h1, TensorProduct.map_tmul,
      Algebra.linearMap_apply, map_one] at h2
    rw [← CoalgHomClass.map_comp_comul_apply, TensorProduct.map_map]
    exact h2
  · let φ₀ := (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' f.range)).comp P.torus
    let ψ := FDComod.weightFunctional φ₀ 0
    let L : H →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ ψ.rTensor H ∘ₗ Coalgebra.comul
    have hL (c : H) : L c ∈ LinearMap.range (Φ : H' →ₗ[k] H) := by
      obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) c
      refine (show c ∈ (LinearMap.range (Φ : H' →ₗ[k] H)).comap L from ?_)
      refine (FDComod.coeffSpan_le_iSup (fun j : {Z : FDComod k H // Simple Z} ↦ j.1)
        (fun Z hZ ↦ ⟨⟨Z, hZ⟩, ⟨Iso.refl Z⟩⟩) M (hH.isActSemisimple M)).trans ?_ hM
      refine iSup_le fun ⟨N, hN⟩ ↦ iSup_le fun ξ ↦ ?_
      rintro _ ⟨v, rfl⟩
      obtain ⟨μ, x, hx, hx0⟩ :=
        ((TriangularFrame.simple_iff_isSimple (F := T)).1 hN).exists_singular
      have htop := T.weightSpace_eq_top (QuotientAddGroup.mk' f.range) (fun i ↦
        (QuotientAddGroup.eq_zero_iff _).2 ⟨R'.root (σ.symm i), by rw [hroot, σ.apply_symm_apply]⟩)
        hx hx0
      have hact (y : N) : FDComod.act ψ N y = if (μ : X ⧸ f.range) = 0 then y else 0 :=
        FDComod.act_weightFunctional_eq φ₀ N (htop ▸ Submodule.mem_top) 0
      rw [Submodule.mem_comap]
      refine (FDComod.lid_rTensor_comul_coeffMap N ξ ψ v).symm ▸ ?_
      by_cases h : (μ : X ⧸ f.range) = 0
      · have h1 : ξ ∘ₗ FDComod.act ψ N = ξ := LinearMap.ext fun y ↦ by
          rw [LinearMap.comp_apply, hact, if_pos h]
        obtain ⟨μ, rfl⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
        rw [h1]
        exact T.coeffSpan_le_range T' hf σ hcoroot ht he' hx hx0
          (FDComod.coeffMap_mem_coeffSpan N ξ v)
      · have h1 : ξ ∘ₗ FDComod.act ψ N = 0 := LinearMap.ext fun y ↦ by
          rw [LinearMap.comp_apply, hact, if_neg h, map_zero, LinearMap.zero_apply]
        rw [h1]
        refine ⟨0, ?_⟩
        simp [FDComod.coeffMap_apply]
    have hLa : L a = a := by
      have h := congrArg ((TensorProduct.lid k H).toLinearMap ∘ₗ (Finsupp.lapply 0 ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap :
          AddMonoidAlgebra k (X ⧸ f.range) →ₗ[k] k).rTensor H) ha
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor, TensorProduct.map_map] at h
      refine h.trans ?_
      simp
    exact hLa ▸ hL a

end HopfAlgebra.Pinning
