import Canon.Lemmas.BordismPresentation.StringNet.Closed.Absorb
import Canon.Lemmas.BordismPresentation.StringNet.Closed.KernelInclusion
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniv
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Onto
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.PlaquetteAlgebra
import Canon.TensorCat.SphericalFusion

/-!
# String nets of a surface are the vectors fixed by the plaquettes

For finitely many points of a surface and commuting idempotent plaquette operators the inclusion
maps the vectors fixed by all of them bijectively to the string nets of the surface: such an
operator absorbs the replacements round its point. For a drawn decomposition and a realisation of
the normal forms this is the comparison of the two spaces of the closed surface.

## Main results

* `BordismPresentation.StringNets.bijective_inclusion_comp_fixed`: the fixed vectors.
* `BordismPresentation.StringNets.exists_closedSpace_equiv`: the closed surface.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Function
open Set hiding inclusion
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k]

/-- **The projector on the fixed vectors**, built from commuting idempotents that the inclusion
does not see. -/
theorem exists_fixed_projector {W W' ι : Type*} [Finite ι] [AddCommGroup W] [Module k W]
    [AddCommGroup W'] [Module k W'] (f : W →ₗ[k] W') (B : ι → Module.End k W)
    (hidem : ∀ i, IsIdempotentElem (B i)) (hcomm : ∀ i j, Commute (B i) (B j))
    (hf : ∀ i, f ∘ₗ B i = f) :
    ∃ E : Module.End k W, (∀ x, E x ∈ ⨅ i, LinearMap.ker (B i - 1)) ∧ (∀ i, E * B i = E) ∧
      (∀ x ∈ ⨅ i, LinearMap.ker (B i - 1), E x = x) ∧ f ∘ₗ E = f := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ E : Module.End k W, (∀ i ∈ s, B i * E = E ∧ E * B i = E) ∧
      (∀ x, (∀ i ∈ s, B i x = x) → E x = x) ∧ f ∘ₗ E = f ∧ ∀ j, Commute (B j) E by
    obtain ⟨E, h₁, h₂, h₃, -⟩ := H Finset.univ
    have hmem : ∀ x, x ∈ ⨅ i, LinearMap.ker (B i - 1) ↔ ∀ i, B i x = x := fun x => by
      simp [sub_eq_zero]
    exact ⟨E, fun x => (hmem _).2 fun i => LinearMap.congr_fun (h₁ i (Finset.mem_univ _)).1 x,
      fun i => (h₁ i (Finset.mem_univ _)).2, fun x hx => h₂ x fun i _ => (hmem x).1 hx i, h₃⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun _ _ => rfl, LinearMap.comp_id f, fun _ => Commute.one_right _⟩
  | @insert i s _ ih =>
    obtain ⟨E, h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨B i * E, fun j hj => ?_, fun x hx => ?_, ?_, fun j => (hcomm j i).mul_right (h₄ j)⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨by rw [← mul_assoc, (hidem j).eq],
          by rw [mul_assoc, ← (h₄ j).eq, ← mul_assoc, (hidem j).eq]⟩
      · exact ⟨by rw [← mul_assoc, (hcomm j i).eq, mul_assoc, (h₁ j hj).1],
          by rw [mul_assoc, (h₁ j hj).2]⟩
    · rw [Module.End.mul_apply, h₂ x fun j hj => hx j (Finset.mem_insert_of_mem hj),
        hx i (Finset.mem_insert_self i s)]
    · rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hf, h₃]

variable [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C] {S : Type s} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- **The string nets of the surface are the vectors fixed by the plaquettes.** -/
theorem bijective_inclusion_comp_fixed {P : Set S} (hP : P.Finite) {ι : Type*} [Finite ι]
    (pt : ι → S) (hι : ∀ p ∈ P, ∃ i, pt i = p) (hpt : ∀ i, pt i ∈ P)
    (B : ι → Module.End k (NetSpace k C σ Pᶜ)) (hB : ∀ i, IsPlaquette k P (pt i) (B i))
    (hidem : ∀ i, IsIdempotentElem (B i)) (hcomm : ∀ i j, Commute (B i) (B j)) :
    Function.Bijective (inclusion k σ (subset_univ Pᶜ) ∘ₗ
      (⨅ i, LinearMap.ker (B i - 1)).subtype) := by
  have hC : IsUnitCentral C :=
    isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective
  obtain ⟨E, hE, hEB, hfix, hincl⟩ := exists_fixed_projector
    (inclusion k σ (subset_univ Pᶜ)) B hidem hcomm
    fun i => inclusion_comp_plaquette hC hP (hpt i) (hB i)
  have hker : LinearMap.ker (inclusion k σ (subset_univ Pᶜ)) ≤ LinearMap.ker E := by
    refine ker_inclusion_le_ker hC hP E fun p hp g hg hgc hgP G G' hag hgen L c hv hv' => ?_
    obtain ⟨i, rfl⟩ := hι p hp
    have := congrArg E
      (plaquette_netClass_eq_of_hasValue hC hP (hB i) hg hgc hgP hag hgen hv hv')
    rwa [← Module.End.mul_apply, ← Module.End.mul_apply, hEB] at this
  refine ⟨fun x y hxy => Subtype.ext ?_, fun v => ?_⟩
  · have h0 : x.1 - y.1 ∈ LinearMap.ker (inclusion k σ (subset_univ Pᶜ)) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hxy
    have := hker h0
    rwa [LinearMap.mem_ker, map_sub, hfix _ x.2, hfix _ y.2, sub_eq_zero] at this
  · obtain ⟨u, rfl⟩ := inclusion_surjective hP v
    exact ⟨⟨E u, hE u⟩, LinearMap.congr_fun hincl u⟩

/-- **The string nets of the closed surface from a realisation of the normal forms.** -/
theorem exists_closedSpace_equiv {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M)
    (Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
    (hplaquette : ∀ p : V, IsPlaquette k (range Δ.point) (Δ.point p)
      (Φ.toLinearMap ∘ₗ _root_.StringNet.plaquette k (C := C) M o base.1 p ∘ₗ
        Φ.symm.toLinearMap)) :
    ∃ Φc : _root_.StringNet.closedSpace k C M o base.1 ≃ₗ[k] NetSpace k C σ univ,
      inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ Φ.toLinearMap =
        Φc.toLinearMap ∘ₗ _root_.StringNet.toClosed k C M o base.1 := by
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  set B₀ := _root_.StringNet.plaquette k (C := C) M o base.1
  have hconj : ∀ p, Φ.conj (B₀ p) = Φ.toLinearMap ∘ₗ B₀ p ∘ₗ Φ.symm.toLinearMap := fun p => by
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc]
  have hidem := fun p => _root_.StringNet.isIdempotentElem_plaquette k (C := C) M o base.1 base.2 p
  have hcomm := fun p q => _root_.StringNet.commute_plaquette k (C := C) M o base.1 p q
  obtain ⟨hinj, -⟩ := bijective_inclusion_comp_fixed (finite_range Δ.point) Δ.point
    (fun p hp => hp) (fun p => mem_range_self p) (fun p => Φ.conj (B₀ p))
    (fun p => hconj p ▸ hplaquette p)
    (fun p => (hidem p).map (Φ.conjAlgEquiv k).toMonoidHom)
    (fun p q => (hcomm p q).map (Φ.conjAlgEquiv k).toMonoidHom)
  set f := inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ Φ.toLinearMap with hf
  -- the inclusion does not see the plaquettes
  have hfB : ∀ p, f ∘ₗ B₀ p = f := fun p => by
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (inclusion_comp_plaquette
      (isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective)
      (finite_range Δ.point) (mem_range_self p) (hplaquette p)) (Φ x)
    simpa [hf] using h
  obtain ⟨T, hT, -, -, hTf⟩ := exists_fixed_projector
    (f.prod (_root_.StringNet.toClosed k C M o base.1)) B₀ hidem hcomm fun p => by
      rw [LinearMap.prod_comp, hfB p,
        _root_.StringNet.toClosed_comp_plaquette k C M o base.1 base.2 p]
  obtain ⟨tinj, -⟩ := _root_.StringNet.bijective_toClosed_comp_subtype_plaquette k C M o
    base.1 base.2
  have hinj' : ∀ x ∈ ⨅ p, LinearMap.ker (B₀ p - 1), f x = 0 → x = 0 := fun x hx h0 => by
    have hΦ : Φ x ∈ ⨅ p, LinearMap.ker (Φ.conj (B₀ p) - 1) := by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
        Module.End.one_apply] at hx ⊢
      intro p
      rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply, hx p]
    exact Φ.map_eq_zero_iff.1 (congrArg Subtype.val
      (@hinj ⟨Φ x, hΦ⟩ 0 (by simpa [hf] using h0)))
  have hTx : ∀ x, f (T x) = f x ∧
      _root_.StringNet.toClosed k C M o base.1 (T x) = _root_.StringNet.toClosed k C M o base.1 x :=
    fun x => Prod.ext_iff.1 (LinearMap.congr_fun hTf x)
  have hk : _root_.StringNet.crossRelations k C M o base.1 = LinearMap.ker f := by
    rw [← _root_.StringNet.ker_toClosed]
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · have h0 : T x = 0 := congrArg Subtype.val (@tinj ⟨T x, hT x⟩ 0 (by
        simpa using (hTx x).2.trans hx))
      rw [LinearMap.mem_ker, ← (hTx x).1, h0, map_zero]
    · have h0 : T x = 0 := hinj' _ (hT x) ((hTx x).1.trans hx)
      rw [LinearMap.mem_ker, ← (hTx x).2, h0, map_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective
    ((inclusion_surjective (finite_range Δ.point)).comp Φ.surjective)), rfl⟩

end BordismPresentation.StringNets
