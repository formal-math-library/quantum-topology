/-
First-order deformations of torsors on a two-chart curve.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.SplitFamily
import Mathlib.RingTheory.Flat.Equalizer

/-!
# First-order deformations

For a torsor `T` on a two-chart curve over `k` the classes of lifts over `k ⊕ M` are, naturally in
`M`, `M ⊗` the cokernel of the Čech map of the adjoint bundle, and the automorphisms of a split
lift over `T` are `M ⊗` its sections.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_classes`: the classes of lifts.
* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift.autSections`: the automorphisms.
-/

noncomputable section

open HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

section Product

variable {k : Type u} [Field k] {M P Q : Type u} [AddCommMonoid M] [Module k M] [AddCommMonoid P]
  [Module k P] [AddCommMonoid Q] [Module k Q]

/-- A tensor with a product is determined by its two projections. -/
theorem lTensor_prod_ext {u u' : M ⊗[k] (P × Q)}
    (h₀ : (LinearMap.fst k P Q).lTensor M u = (LinearMap.fst k P Q).lTensor M u')
    (h₁ : (LinearMap.snd k P Q).lTensor M u = (LinearMap.snd k P Q).lTensor M u') : u = u' := by
  have key : ∀ w : M ⊗[k] (P × Q), (LinearMap.inl k P Q).lTensor M
      ((LinearMap.fst k P Q).lTensor M w) + (LinearMap.inr k P Q).lTensor M
        ((LinearMap.snd k P Q).lTensor M w) = w := fun w ↦ by
    induction w with
    | zero => simp
    | tmul m v => simp [← tmul_add]
    | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
  rw [← key u, h₀, h₁, key]

/-- Two tensors are the projections of one tensor with the product. -/
theorem exists_lTensor_prod (t₀ : M ⊗[k] P) (t₁ : M ⊗[k] Q) :
    ∃ v : M ⊗[k] (P × Q), (LinearMap.fst k P Q).lTensor M v = t₀ ∧
      (LinearMap.snd k P Q).lTensor M v = t₁ :=
  ⟨(LinearMap.inl k P Q).lTensor M t₀ + (LinearMap.inr k P Q).lTensor M t₁,
    by simp [map_add, ← LinearMap.lTensor_comp_apply], by
    simp [map_add, ← LinearMap.lTensor_comp_apply]⟩

/-- The maps of the two factors of a tensor commute. -/
theorem lTensor_rTensor_comm {M' : Type u} [AddCommMonoid M'] [Module k M'] (g : P →ₗ[k] Q)
    (f : M →ₗ[k] M') (t : M ⊗[k] P) :
    g.lTensor M' (f.rTensor P t) = f.rTensor Q (g.lTensor M t) := by
  induction t with
  | zero => simp
  | tmul m x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Values agree when the difference is in the set on which a linear map vanishes. -/
theorem apply_eq_apply_iff_of_eq_zero_iff {X Y : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (f : X →ₗ[k] Y) (S : Submodule k X)
    (hf : ∀ x, f x = 0 ↔ x ∈ S) (x y : X) : f x = f y ↔ x - y ∈ S := by
  rw [← hf, map_sub, sub_eq_zero]

/-- A tensor killed by a map is a tensor with its kernel. -/
theorem exists_lTensor_ker {N X Y : Type u} [AddCommGroup N] [Module k N] [AddCommGroup X]
    [Module k X] [AddCommGroup Y] [Module k Y] (f : X →ₗ[k] Y) (v : N ⊗[k] X)
    (h : f.lTensor N v = 0) : ∃ u, (LinearMap.ker f).subtype.lTensor N u = v :=
  (Module.Flat.lTensor_exact N (LinearMap.exact_subtype_ker_map f) v).1 h

end Product

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  {T : TwoChartTorsor H C k}

/-- The closed fibre of a chart is kept by the map of a linear map. -/
theorem map_fst_map {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    (φ : M →ₗ[k] N) (A : Type u) [CommRing A] [Algebra k A]
    (x : TrivSqZeroExt k M ⊗[k] A) :
    Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k N) (AlgHom.id k A)
        (Algebra.TensorProduct.map (TrivSqZeroExt.map φ) (AlgHom.id k A) x) =
      Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k M) (AlgHom.id k A) x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

namespace SplitLift

/-- The split lifts are functorial in the space. -/
theorem exists_map {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    (S : SplitLift M T) (S' : SplitLift N T) (φ : M →ₗ[k] N) :
    ∃ d : Hom (TrivSqZeroExt.map φ) S.obj S'.obj, (∀ a, d.map (S.incl.map a) = S'.incl.map a) ∧
      (∀ a, S'.proj.map₀ (d.map₀ a) = S.proj.map₀ a) ∧
      (∀ a, S'.proj.map₁ (d.map₁ a) = S.proj.map₁ a) ∧
      ∀ a, S'.proj.map (d.map a) = S.proj.map a := by
  obtain ⟨d, ⟨h₀, h₁, h⟩, -⟩ := S.incl.existsUnique_factor (χ := TrivSqZeroExt.map φ)
    (χ' := Algebra.ofId k (TrivSqZeroExt k N)) (fun r ↦ ((TrivSqZeroExt.map φ).commutes r).symm)
    S'.incl
  have e₀ : S'.proj.hom₀.comp d.hom₀ (χ := Algebra.TensorProduct.map
      (TrivSqZeroExt.fstHom k k M) (AlgHom.id k C.A₀)) (fun x ↦ (map_fst_map φ _ x).symm) =
      S.proj.hom₀ := S.incl.hom₀.ext_of_apply fun a ↦
    (congrArg S'.proj.map₀ (DFunLike.congr_fun h₀ a)).trans
      ((S'.proj_incl₀ a).trans (S.proj_incl₀ a).symm)
  have e₁ : S'.proj.hom₁.comp d.hom₁ (χ := Algebra.TensorProduct.map
      (TrivSqZeroExt.fstHom k k M) (AlgHom.id k C.A₁)) (fun x ↦ (map_fst_map φ _ x).symm) =
      S.proj.hom₁ := S.incl.hom₁.ext_of_apply fun a ↦
    (congrArg S'.proj.map₁ (DFunLike.congr_fun h₁ a)).trans
      ((S'.proj_incl₁ a).trans (S.proj_incl₁ a).symm)
  have e : S'.proj.homOverlap.comp d.homOverlap (χ := Algebra.TensorProduct.map
      (TrivSqZeroExt.fstHom k k M) (AlgHom.id k C.A)) (fun x ↦ (map_fst_map φ _ x).symm) =
      S.proj.homOverlap := S.incl.homOverlap.ext_of_apply fun a ↦
    (congrArg S'.proj.map (DFunLike.congr_fun h a)).trans
      ((S'.proj_incl a).trans (S.proj_incl a).symm)
  exact ⟨d, DFunLike.congr_fun h,
    fun a ↦ DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e₀) a,
    fun a ↦ DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e₁) a,
    fun a ↦ DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e) a⟩

variable [Algebra.FiniteType k H] {n : ℕ} (b : Module.Basis (Fin n) k (PointDerivation k H))
  {a : Fin n → Fin n → H} (ha : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ a i j)

/-- The forms of sections are natural in the space. -/
theorem mapForms_rowForms
    {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    (S : SplitLift M T) (S' : SplitLift N T) (φ : M →ₗ[k] N)
    (d : Hom (TrivSqZeroExt.map φ) S.obj S'.obj) (hd : ∀ x, d.map (S.incl.map x) = S'.incl.map x)
    (hJ : ∀ i ∈ S.proj.homOverlap.ker, d.homOverlap.toAlgHom i ∈ S'.proj.homOverlap.ker)
    (t : M ⊗[k] T.P.rows (fun i l ↦ antipode k (a l i))) :
    d.homOverlap.mapForms hJ (S.rowForms b ha t) = S'.rowForms b ha (φ.rTensor _ t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m v =>
    refine Subtype.ext (LinearMap.ext fun h ↦ ?_)
    show d.homOverlap.toAlgHom (algebraMap _ S.obj.P.A (chartInr M C.A m) *
        S.incl.map ((T.P.adjointRowsEquiv b ha v).1 h)) =
      algebraMap _ S'.obj.P.A (chartInr N C.A (φ m)) *
        S'.incl.map ((T.P.adjointRowsEquiv b ha v).1 h)
    rw [map_mul, d.homOverlap.map_algebraMap, ← hd]
    congr 2
    simp

variable [Module.Finite k M]

/-- The classes of forms are natural in the space. -/
theorem formClass_mapForms
    {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    [Module.Finite k N]
    (S : SplitLift M T) (S' : SplitLift N T) (φ : M →ₗ[k] N)
    (d : Hom (TrivSqZeroExt.map φ) S.obj S'.obj) (hd : ∀ x, d.map (S.incl.map x) = S'.incl.map x)
    (hJ : ∀ i ∈ S.proj.homOverlap.ker, d.homOverlap.toAlgHom i ∈ S'.proj.homOverlap.ker)
    (δ : adjointForms S.obj.P.coaction S.proj.homOverlap.ker) :
    S'.formClass b ha (d.homOverlap.mapForms hJ δ) = φ.rTensor _ (S.formClass b ha δ) := by
  obtain ⟨t, rfl⟩ := (S.bijective_rowForms b ha).2 δ
  exact (congrArg (S'.formClass b ha) (mapForms_rowForms b ha S S' φ d hd hJ t)).trans <|
    (S'.formClass_rowForms b ha (φ.rTensor _ t)).trans <| (lTensor_rTensor_comm _ φ t).trans <|
      congrArg (φ.rTensor _) (S.formClass_rowForms b ha t).symm

/-- Forms have the same class exactly when they differ by a Čech difference. -/
theorem formClass_eq_iff (S : SplitLift M T)
    (δ δ' : adjointForms S.obj.P.coaction S.proj.homOverlap.ker) :
    S.formClass b ha δ = S.formClass b ha δ' ↔ δ - δ' ∈ LinearMap.range S.proj.formsCech :=
  apply_eq_apply_iff_of_eq_zero_iff (S.formClass b ha) _ (S.formClass_eq_zero_iff b ha) δ δ'

/-- A tensor of sections as a pair of forms on the charts. -/
def sectionPair (S : SplitLift M T) : M ⊗[k] T.sections (fun i l ↦ antipode k (a l i)) 0 →ₗ[k]
    adjointForms S.obj.P₀.coaction S.proj.hom₀.ker ×
      adjointForms S.obj.P₁.coaction S.proj.hom₁.ker :=
  ((S.rowForms₀ b ha ∘ₗ (LinearMap.fst k _ _).lTensor M).prod
    (S.rowForms₁ b ha ∘ₗ (LinearMap.snd k _ _).lTensor M)) ∘ₗ
      (T.sections (fun i l ↦ antipode k (a l i)) 0).subtype.lTensor M

omit [Module.Finite k M] in
/-- The pair of forms of a tensor of sections has equal restrictions. -/
theorem sectionPair_mem_ker (S : SplitLift M T)
    (u : M ⊗[k] T.sections (fun i l ↦ antipode k (a l i)) 0) :
    S.sectionPair b ha u ∈ LinearMap.ker S.proj.formsCech := by
  rw [LinearMap.mem_ker]
  refine (S.formsCech_rowForms b ha _ _).trans ?_
  rw [← lTensor_cech_zero]
  refine (congrArg (S.rowForms b ha) ?_).trans (map_zero _)
  rw [← LinearMap.lTensor_comp_apply, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

/-- The pair of forms determines the tensor of sections. -/
theorem injective_sectionPair (S : SplitLift M T) :
    Function.Injective (S.sectionPair b ha) := fun u u' h' ↦ by
  simp only [sectionPair, LinearMap.comp_apply,
    LinearMap.prod_apply, Function.prod_apply, Prod.mk.injEq] at h'
  refine Module.Flat.lTensor_preserves_injective_linearMap
    (T.sections (fun i l ↦ antipode k (a l i)) 0).subtype (Submodule.injective_subtype _) ?_
  exact lTensor_prod_ext ((S.bijective_rowForms₀ b ha).1 h'.1) ((S.bijective_rowForms₁ b ha).1 h'.2)

/-- Forms on the charts with equal restrictions come from a tensor of sections. -/
theorem exists_sectionPair_eq (S : SplitLift M T)
    (t₀ : M ⊗[k] T.P₀.rows (fun i l ↦ antipode k (a l i)))
    (t₁ : M ⊗[k] T.P₁.rows (fun i l ↦ antipode k (a l i)))
    (h : S.proj.formsCech (S.rowForms₀ b ha t₀, S.rowForms₁ b ha t₁) = 0) :
    ∃ u, S.sectionPair b ha u = (S.rowForms₀ b ha t₀, S.rowForms₁ b ha t₁) := by
  obtain ⟨v, hv₀, hv₁⟩ := exists_lTensor_prod (M := M) t₀ t₁
  have he : S.rowForms b ha ((T.cech (fun i l ↦ antipode k (a l i)) 0).lTensor M v) = 0 :=
    (congrArg (S.rowForms b ha) ((lTensor_cech_zero v).trans
      (congrArg₂ (fun x y ↦ T.ι₀.mapRows.lTensor M x - T.ι₁.mapRows.lTensor M y) hv₀ hv₁))).trans
      ((S.formsCech_rowForms b ha t₀ t₁).symm.trans h)
  obtain ⟨u, hu⟩ := exists_lTensor_ker (T.cech (fun i l ↦ antipode k (a l i)) 0) v
    ((S.bijective_rowForms b ha).1 (he.trans (map_zero (S.rowForms b ha)).symm))
  exact ⟨u, Prod.ext (congrArg (S.rowForms₀ b ha) ((congrArg _ hu).trans hv₀))
    (congrArg (S.rowForms₁ b ha) ((congrArg _ hu).trans hv₁))⟩

/-- Pairs of forms on the charts are forms of pairs of sections. -/
theorem exists_rowForms_pair (S : SplitLift M T)
    (ε : adjointForms S.obj.P₀.coaction S.proj.hom₀.ker ×
      adjointForms S.obj.P₁.coaction S.proj.hom₁.ker) :
    ∃ t₀ t₁, (S.rowForms₀ b ha t₀, S.rowForms₁ b ha t₁) = ε :=
  ⟨_, _, Prod.ext ((S.bijective_rowForms₀ b ha).2 ε.1).choose_spec
    ((S.bijective_rowForms₁ b ha).2 ε.2).choose_spec⟩

/-- Forms on the charts with equal restrictions are the forms of a tensor of sections. -/
theorem exists_sectionPair_eq_of_mem_ker (S : SplitLift M T)
    (ε : LinearMap.ker S.proj.formsCech) : ∃ u, S.sectionPair b ha u = ε.1 := by
  obtain ⟨t₀, t₁, e⟩ := S.exists_rowForms_pair b ha ε.1
  exact (S.exists_sectionPair_eq b ha t₀ t₁ ((congrArg S.proj.formsCech e).trans ε.2)).imp
    fun _ hu ↦ hu.trans e

/-- The automorphisms of a split lift over `T` are the tensors of sections. -/
def autSections (S : SplitLift M T) : M ⊗[k] T.sections (fun i l ↦ antipode k (a l i)) 0 ≃
    {d : Hom (AlgHom.id k (TrivSqZeroExt k M)) S.obj S.obj // S.proj.IsOver d} :=
  (Equiv.ofBijective
      (fun u ↦ (⟨S.sectionPair b ha u, S.sectionPair_mem_ker b ha u⟩ :
        LinearMap.ker S.proj.formsCech))
      ⟨fun _ _ h ↦ S.injective_sectionPair b ha (congrArg Subtype.val h),
        fun ε ↦ (S.exists_sectionPair_eq_of_mem_ker b ha ε).imp fun _ hu ↦ Subtype.ext hu⟩).trans
    (Hom.autEquiv (S.proj.isSquareZero TrivSqZeroExt.fst_surjective (ker_fstHom_sq M)))

/-- Addition of sections is composition of automorphisms. -/
theorem autSections_add (S : SplitLift M T)
    (u u' : M ⊗[k] T.sections (fun i l ↦ antipode k (a l i)) 0) :
    (S.autSections b ha (u + u')).1.map₀ =
        (S.autSections b ha u).1.map₀.comp (S.autSections b ha u').1.map₀ ∧
      (S.autSections b ha (u + u')).1.map₁ =
        (S.autSections b ha u).1.map₁.comp (S.autSections b ha u').1.map₁ ∧
      (S.autSections b ha (u + u')).1.map =
        (S.autSections b ha u).1.map.comp (S.autSections b ha u').1.map := by
  have hq := S.proj.isSquareZero TrivSqZeroExt.fst_surjective (ker_fstHom_sq M)
  have h := Hom.autOfForms_add hq ⟨S.sectionPair b ha u, S.sectionPair_mem_ker b ha u⟩
    ⟨S.sectionPair b ha u', S.sectionPair_mem_ker b ha u'⟩
  have e : (⟨S.sectionPair b ha (u + u'), S.sectionPair_mem_ker b ha (u + u')⟩ :
      LinearMap.ker S.proj.formsCech) =
      ⟨S.sectionPair b ha u, S.sectionPair_mem_ker b ha u⟩ +
        ⟨S.sectionPair b ha u', S.sectionPair_mem_ker b ha u'⟩ :=
    Subtype.ext (map_add (S.sectionPair b ha) u u')
  exact ⟨(congrArg (fun ε ↦ (Hom.autOfForms hq ε).map₀) e).trans h.1,
    (congrArg (fun ε ↦ (Hom.autOfForms hq ε).map₁) e).trans h.2.1,
    (congrArg (fun ε ↦ (Hom.autOfForms hq ε).map) e).trans h.2.2⟩

/-- The classes of lifts are natural in the space. -/
theorem formClass_of_hasClass
    {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    [Module.Finite k N]
    (S : SplitLift M T) (S' : SplitLift N T) (φ : M →ₗ[k] N)
    {hS : S.proj.IsSquareZero} {hS' : S'.proj.IsSquareZero}
    {T' : TwoChartTorsor H C (TrivSqZeroExt k M)} {T'' : TwoChartTorsor H C (TrivSqZeroExt k N)}
    {q' : Hom (TrivSqZeroExt.fstHom k k M) T' T} {q'' : Hom (TrivSqZeroExt.fstHom k k N) T'' T}
    {δ : adjointForms S.obj.P.coaction S.proj.homOverlap.ker}
    {δ' : adjointForms S'.obj.P.coaction S'.proj.homOverlap.ker}
    (h : S.proj.HasClass hS q' δ) (h' : S'.proj.HasClass hS' q'' δ')
    (d : Hom (TrivSqZeroExt.map φ) T' T'') (hd₀ : ∀ a, q''.map₀ (d.map₀ a) = q'.map₀ a)
    (hd₁ : ∀ a, q''.map₁ (d.map₁ a) = q'.map₁ a) :
    S'.formClass b ha δ' = φ.rTensor _ (S.formClass b ha δ) := by
  obtain ⟨c, hc, hc₀, hc₁, hc'⟩ := exists_map S S' φ
  exact ((formClass_eq_iff b ha S' _ _).2
    (h'.iff_sub_mem_range.1 (h.map d hc₀ hc₁ hc' hd₀ hd₁))).trans
    (formClass_mapForms b ha S S' φ c hc (Hom.HasClass.map_mem_ker hc') δ)

end SplitLift

variable [Algebra.FiniteType k H] {n : ℕ} (b : Module.Basis (Fin n) k (PointDerivation k H))
  {a : Fin n → Fin n → H} (ha : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ a i j)

variable (T) in
include ha in
/-- The classes of lifts of `T` over `k ⊕ M` are, naturally in `M`, `M ⊗ coker (cech c' 0)` for
the contragredient adjoint matrix `c'`. -/
theorem exists_classes [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) :
    ∃ κ : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
        [Module.Finite k M] (T' : TwoChartTorsor H C (TrivSqZeroExt k M)),
        Hom (TrivSqZeroExt.fstHom k k M) T' T →
          M ⊗[k] (T.P.rows (fun i l ↦ antipode k (a l i)) ⧸
            LinearMap.range (T.cech (fun i l ↦ antipode k (a l i)) 0)),
      (∀ (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
        [Module.Finite k M],
        (∀ y, ∃ (T' : TwoChartTorsor H C (TrivSqZeroExt k M)) (q' : Hom _ T' T), κ M T' q' = y) ∧
        ∀ (T' T'' : TwoChartTorsor H C (TrivSqZeroExt k M)) (q' : Hom _ T' T)
          (q'' : Hom _ T'' T), κ M T' q' = κ M T'' q'' ↔
            ∃ d : Hom (AlgHom.id k (TrivSqZeroExt k M)) T' T'',
              (∀ a, q''.map₀ (d.map₀ a) = q'.map₀ a) ∧ ∀ a, q''.map₁ (d.map₁ a) = q'.map₁ a) ∧
      ∀ (M N : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
        [Module.Finite k M] [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
        [Module.Finite k N] (φ : M →ₗ[k] N) (T' : TwoChartTorsor H C (TrivSqZeroExt k M))
        (T'' : TwoChartTorsor H C (TrivSqZeroExt k N)) (q' : Hom _ T' T) (q'' : Hom _ T'' T)
        (d : Hom (TrivSqZeroExt.map φ) T' T''), (∀ a, q''.map₀ (d.map₀ a) = q'.map₀ a) →
          (∀ a, q''.map₁ (d.map₁ a) = q'.map₁ a) →
            κ N T'' q'' = φ.rTensor _ (κ M T' q') := by
  let S := fun (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Module kᵐᵒᵖ M)
    (_ : IsCentralScalar k M) ↦ (exists_splitLift M T).some
  choose δ hδ using fun (M : Type u) (i₁ : AddCommGroup M) (i₂ : Module k M)
    (i₃ : Module kᵐᵒᵖ M) (i₄ : IsCentralScalar k M)
    (T' : TwoChartTorsor H C (TrivSqZeroExt k M)) (q' : Hom (TrivSqZeroExt.fstHom k k M) T' T) ↦
      Hom.exists_hasClass
        ((S M i₁ i₂ i₃ i₄).proj.isSquareZero TrivSqZeroExt.fst_surjective (ker_fstHom_sq M)) hμ
        TrivSqZeroExt.fst_surjective (ker_fstHom_sq M) q'
  refine ⟨fun M i₁ i₂ i₃ i₄ _ T' q' ↦
      (S M i₁ i₂ i₃ i₄).formClass b ha (δ M i₁ i₂ i₃ i₄ T' q'),
    fun M i₁ i₂ i₃ i₄ _ ↦ ⟨fun y ↦ ?_, fun T' T'' q' q'' ↦ ?_⟩,
    fun M N i₁ i₂ i₃ i₄ _ j₁ j₂ j₃ j₄ _ φ T' T'' q' q'' d hd₀ hd₁ ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀⟩ := (S M i₁ i₂ i₃ i₄).formClass_surjective b ha y
    obtain ⟨T', q', h⟩ := Hom.exists_lift_hasClass
      ((S M i₁ i₂ i₃ i₄).proj.isSquareZero TrivSqZeroExt.fst_surjective (ker_fstHom_sq M)) δ₀
    exact ⟨T', q', ((SplitLift.formClass_eq_iff b ha (S M i₁ i₂ i₃ i₄) _ _).2
      ((hδ M i₁ i₂ i₃ i₄ T' q').iff_sub_mem_range.1 h)).trans hδ₀⟩
  · exact (SplitLift.formClass_eq_iff b ha (S M i₁ i₂ i₃ i₄) _ _).trans
      ((hδ M i₁ i₂ i₃ i₄ T' q').exists_hom_iff (hδ M i₁ i₂ i₃ i₄ T'' q'')).symm
  · exact SplitLift.formClass_of_hasClass b ha (S M i₁ i₂ i₃ i₄) (S N j₁ j₂ j₃ j₄) φ
      (hδ M i₁ i₂ i₃ i₄ T' q') (hδ N j₁ j₂ j₃ j₄ T'' q'') d hd₀ hd₁

end ClassicalLanglands.BunG.TwoChartTorsor
