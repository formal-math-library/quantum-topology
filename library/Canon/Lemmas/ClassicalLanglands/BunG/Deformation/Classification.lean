/-
Classes of deformations of families of torsors on a two-chart curve.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Unobstructed
import Mathlib.LinearAlgebra.Prod

/-!
# Deformations of a family of torsors on a curve

Let `q : E → D` be a lift of a family of torsors along a square-zero surjection of the parameters.
On each chart any other lift is isomorphic to `E`; on the overlap the two isomorphisms differ by
an adjoint form, defined up to Čech differences of forms on the charts.  So the classes of lifts
are the cokernel of the Čech difference of adjoint forms and the automorphisms of `E` over `D`
are its kernel, functorially in the thickening.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.formsCech`: the Čech difference of adjoint forms.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.HasClass`: a lift has the class of a form.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.autEquiv`: automorphisms are the kernel.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_hasClass`, `.exists_lift_hasClass`: every
  lift has a class and every form is the class of a lift.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.HasClass.exists_hom_iff`: lifts are isomorphic
  exactly when their classes differ by a Čech difference.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.HasClass.map`: functoriality.
-/

noncomputable section

open HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B}
  {T' : AffineTorsor k H B'}

/-- A map over `ψ` as a map over another name of `ψ`. -/
def copy (f : Hom ψ T T') {χ : B →ₐ[k] B'} (h : ∀ b, χ b = ψ b) : Hom χ T T' :=
  ⟨f.toAlgHom, f.isEquivariant, fun b ↦ (f.map_algebraMap b).trans (by rw [h])⟩

@[simp]
theorem copy_toAlgHom (f : Hom ψ T T') {χ : B →ₐ[k] B'} (h : ∀ b, χ b = ψ b) :
    (f.copy h).toAlgHom = f.toAlgHom :=
  rfl

end HopfAlgebra.AffineTorsor.Hom

namespace ClassicalLanglands.BunG.TwoChartTorsor.Hom

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R''] {f : R' →ₐ[k] R} {D : TwoChartTorsor H C R} {E D' D'' : TwoChartTorsor H C R'}
  (q : Hom f E D)

@[simp]
theorem hom₀_toAlgHom : q.hom₀.toAlgHom = q.map₀ :=
  rfl

@[simp]
theorem hom₁_toAlgHom : q.hom₁.toAlgHom = q.map₁ :=
  rfl

@[simp]
theorem homOverlap_toAlgHom : q.homOverlap.toAlgHom = q.map :=
  rfl

/-- Restriction from the first chart preserves the kernels of a map. -/
theorem ι₀_mem_ker : ∀ i ∈ q.hom₀.ker, E.ι₀.toAlgHom i ∈ q.homOverlap.ker := fun i hi ↦ by
  show q.map (E.ι₀.toAlgHom i) = 0
  rw [q.map_ι₀, show q.map₀ i = 0 from hi, map_zero]

/-- Restriction from the second chart preserves the kernels of a map. -/
theorem ι₁_mem_ker : ∀ i ∈ q.hom₁.ker, E.ι₁.toAlgHom i ∈ q.homOverlap.ker := fun i hi ↦ by
  show q.map (E.ι₁.toAlgHom i) = 0
  rw [q.map_ι₁, show q.map₁ i = 0 from hi, map_zero]

/-- The Čech difference `(ε₀, ε₁) ↦ ε₀ - ε₁` of adjoint forms with values in the kernels of a
lift. -/
def formsCech :
    adjointForms E.P₀.coaction q.hom₀.ker × adjointForms E.P₁.coaction q.hom₁.ker →ₗ[k]
    adjointForms E.P.coaction q.homOverlap.ker where
  toFun x := E.ι₀.mapForms q.ι₀_mem_ker x.1 - E.ι₁.mapForms q.ι₁_mem_ker x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
    exact (smul_sub r (E.ι₀.mapForms q.ι₀_mem_ker x.1) (E.ι₁.mapForms q.ι₁_mem_ker x.2)).symm

/-- The Čech difference of a pair of forms. -/
theorem formsCech_apply (ε₀ : adjointForms E.P₀.coaction q.hom₀.ker)
    (ε₁ : adjointForms E.P₁.coaction q.hom₁.ker) : q.formsCech (ε₀, ε₁) =
      E.ι₀.mapForms q.ι₀_mem_ker ε₀ - E.ι₁.mapForms q.ι₁_mem_ker ε₁ :=
  rfl

/-- The kernels of a lift on the charts and on the overlap square to zero. -/
structure IsSquareZero : Prop where
  sq₀ : q.hom₀.ker ^ 2 = ⊥
  sq₁ : q.hom₁.ker ^ 2 = ⊥
  sq : q.homOverlap.ker ^ 2 = ⊥

/-- A lift along a square-zero surjection of the parameters is square-zero. -/
theorem isSquareZero (hf : Function.Surjective f) (sq : RingHom.ker f.toRingHom ^ 2 = ⊥) :
    q.IsSquareZero :=
  ⟨q.hom₀.ker_sq_eq_bot (surjective_map_id hf _) (ker_map_id_sq hf sq _),
    q.hom₁.ker_sq_eq_bot (surjective_map_id hf _) (ker_map_id_sq hf sq _),
    q.homOverlap.ker_sq_eq_bot (surjective_map_id hf _) (ker_map_id_sq hf sq _)⟩

variable {q} in
/-- A comparison of a lift `D'` with `E` through the form `δ`. -/
structure Comparison (hq : q.IsSquareZero) (q' : Hom f D' D)
    (δ : adjointForms E.P.coaction q.homOverlap.ker) where
  /-- The comparison on the first chart. -/
  e₀ : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] C.A₀)) E.P₀ D'.P₀
  /-- The comparison on the second chart. -/
  e₁ : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] C.A₁)) E.P₁ D'.P₁
  /-- The comparison on the overlap. -/
  e : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] C.A)) E.P D'.P
  /-- It lies over `D` on the first chart. -/
  proj₀ : ∀ a, q'.map₀ (e₀.toAlgHom a) = q.map₀ a
  /-- It lies over `D` on the second chart. -/
  proj₁ : ∀ a, q'.map₁ (e₁.toAlgHom a) = q.map₁ a
  /-- It commutes with restriction from the first chart. -/
  comm₀ : ∀ a, e.toAlgHom (E.ι₀.toAlgHom a) = D'.ι₀.toAlgHom (e₀.toAlgHom a)
  /-- It commutes with the twisted restriction from the second chart. -/
  comm₁ : ∀ a, e.toAlgHom ((E.ι₁.twist hq.sq δ).toAlgHom a) = D'.ι₁.toAlgHom (e₁.toAlgHom a)

variable {q} {hq : q.IsSquareZero}

variable (q) in
/-- The lift `D'` has the class of the form `δ`. -/
def HasClass (hq : q.IsSquareZero) (q' : Hom f D' D)
    (δ : adjointForms E.P.coaction q.homOverlap.ker) : Prop :=
  Nonempty (Comparison hq q' δ)

variable (hq) in
/-- Every form is the class of a lift. -/
theorem exists_lift_hasClass (δ : adjointForms E.P.coaction q.homOverlap.ker) :
    ∃ (D' : TwoChartTorsor H C R') (q' : Hom f D' D), q.HasClass hq q' δ :=
  ⟨⟨E.P₀, E.P₁, E.P, E.ι₀, E.ι₁.twist hq.sq δ⟩,
    ⟨q.map₀, q.map₁, q.map, q.map_algebraMap₀, q.map_algebraMap₁, q.map_algebraMap,
      q.isEquivariant₀, q.isEquivariant₁, q.isEquivariant, q.comm₀,
      AlgHom.ext fun a ↦
        ((RingHom.sub_mem_ker_iff _).1 (E.ι₁.twist_apply_sub_mem hq.sq δ a)).trans (q.map_ι₁ a)⟩,
    ⟨⟨.id _, .id _, .id _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩⟩

variable (hq) in
/-- Every lift has a class. -/
theorem exists_hasClass [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hf : Function.Surjective f) (sq : RingHom.ker f.toRingHom ^ 2 = ⊥) (q' : Hom f D' D) :
    ∃ δ, q.HasClass hq q' δ := by
  obtain ⟨e₀, he₀⟩ := q'.hom₀.exists_lift hμ (surjective_map_id hf _) (ker_map_id_sq hf sq _)
    (χ := AlgHom.id k _) (fun _ ↦ rfl) q.hom₀
  obtain ⟨e₁, he₁⟩ := q'.hom₁.exists_lift hμ (surjective_map_id hf _) (ker_map_id_sq hf sq _)
    (χ := AlgHom.id k _) (fun _ ↦ rfl) q.hom₁
  replace he₀ : ∀ a, q'.map₀ (e₀.toAlgHom a) = q.map₀ a := he₀
  replace he₁ : ∀ a, q'.map₁ (e₁.toAlgHom a) = q.map₁ a := he₁
  let e := E.ι₀.extend (χ := AlgHom.id k _) (χ' := (C.res₀ R').restrictScalars k) (fun _ ↦ rfl)
    (D'.ι₀.comp e₀ fun _ ↦ rfl)
  have hid : ∀ b : R' ⊗[k] C.A, AlgHom.id k _ b = b := fun _ ↦ rfl
  have hproj : q'.homOverlap.comp e (χ := Algebra.TensorProduct.map f (AlgHom.id k C.A))
      (fun _ ↦ rfl) = q.homOverlap :=
    E.ι₀.ext_of_apply fun a ↦ (congrArg q'.map (AffineTorsor.Hom.extend_apply _ _ _ a)).trans
      ((q'.map_ι₀ _).trans ((congrArg D.ι₀.toAlgHom (he₀ a)).trans (q.map_ι₀ a).symm))
  let y : AffineTorsor.Hom ((C.res₁ R').restrictScalars k) E.P₁ E.P :=
    (e.inv hid).comp (D'.ι₁.comp e₁ (χ := (C.res₁ R').restrictScalars k) fun _ ↦ rfl)
      fun _ ↦ rfl
  have hy : ∀ a, e.toAlgHom (y.toAlgHom a) = D'.ι₁.toAlgHom (e₁.toAlgHom a) := fun a ↦
    e.apply_inv_apply hid _
  obtain ⟨δ, hδ, -⟩ := E.ι₁.existsUnique_twist hq.sq y fun a ↦ (RingHom.sub_mem_ker_iff _).2 <|
    ((DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom hproj) _).symm.trans
      ((congrArg q'.map (hy a)).trans
        ((q'.map_ι₁ _).trans ((congrArg D.ι₁.toAlgHom (he₁ a)).trans (q.map_ι₁ a).symm))))
  exact ⟨δ, ⟨⟨e₀, e₁, e, he₀, he₁, fun a ↦ AffineTorsor.Hom.extend_apply _ _ _ a,
    fun a ↦ (congrArg e.toAlgHom
      (DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom hδ) a)).trans (hy a)⟩⟩⟩

namespace HasClass

variable {q' : Hom f D' D} {δ δ' : adjointForms E.P.coaction q.homOverlap.ker}

/-- The class of a lift is well defined modulo Čech differences, and only so far. -/
theorem iff_sub_mem_range (h : q.HasClass hq q' δ) :
    q.HasClass hq q' δ' ↔ δ - δ' ∈ LinearMap.range q.formsCech := by
  obtain ⟨C₁⟩ := h
  -- A comparison changed by forms on the charts.
  have key : ∀ ε₀ ε₁ δ₂, δ - δ₂ = q.formsCech (ε₀, ε₁) → ∀ a, (E.ι₁.twist hq.sq δ).toAlgHom
      (((AffineTorsor.Hom.id E.P₁).twist hq.sq₁ ε₁).toAlgHom a) =
        ((AffineTorsor.Hom.id E.P).twist hq.sq (E.ι₀.mapForms q.ι₀_mem_ker ε₀)).toAlgHom
          ((E.ι₁.twist hq.sq δ₂).toAlgHom a) := fun ε₀ ε₁ δ₂ he a ↦ by
    rw [formsCech_apply] at he
    rw [AffineTorsor.Hom.twist_apply_id_twist hq.sq E.ι₁ hq.sq₁ q.hom₁.isStable_ker q.ι₁_mem_ker,
      AffineTorsor.Hom.id_twist_apply, AffineTorsor.Hom.twist_twist]
    refine congrArg (fun δ₃ ↦ (E.ι₁.twist hq.sq δ₃).toAlgHom a) (Subtype.ext ?_)
    have he' := congrArg Subtype.val he
    push_cast at he' ⊢
    exact sub_eq_sub_iff_add_eq_add.1 he' |>.trans (add_comm _ _)
  constructor
  · rintro ⟨C₂⟩
    obtain ⟨ε₀, hε₀, -⟩ := (AffineTorsor.Hom.id E.P₀).existsUnique_twist hq.sq₀
      ((C₁.e₀.inv fun _ ↦ rfl).comp C₂.e₀ fun _ ↦ rfl) fun a ↦ (RingHom.sub_mem_ker_iff _).2 <|
        (C₁.proj₀ _).symm.trans ((congrArg q'.map₀ (C₁.e₀.apply_inv_apply (fun _ ↦ rfl) _)).trans
          (C₂.proj₀ a))
    obtain ⟨ε₁, hε₁, -⟩ := (AffineTorsor.Hom.id E.P₁).existsUnique_twist hq.sq₁
      ((C₁.e₁.inv fun _ ↦ rfl).comp C₂.e₁ fun _ ↦ rfl) fun a ↦ (RingHom.sub_mem_ker_iff _).2 <|
        (C₁.proj₁ _).symm.trans ((congrArg q'.map₁ (C₁.e₁.apply_inv_apply (fun _ ↦ rfl) _)).trans
          (C₂.proj₁ a))
    have he₀ : ∀ a, C₂.e₀.toAlgHom a =
        C₁.e₀.toAlgHom (((AffineTorsor.Hom.id E.P₀).twist hq.sq₀ ε₀).toAlgHom a) := fun a ↦ by
      rw [hε₀]
      exact (C₁.e₀.apply_inv_apply (fun _ ↦ rfl) _).symm
    have he₁ : ∀ a, C₂.e₁.toAlgHom a =
        C₁.e₁.toAlgHom (((AffineTorsor.Hom.id E.P₁).twist hq.sq₁ ε₁).toAlgHom a) := fun a ↦ by
      rw [hε₁]
      exact (C₁.e₁.apply_inv_apply (fun _ ↦ rfl) _).symm
    have he : C₂.e = C₁.e.comp ((AffineTorsor.Hom.id E.P).twist hq.sq
        (E.ι₀.mapForms q.ι₀_mem_ker ε₀)) (fun _ ↦ rfl) :=
      E.ι₀.ext_of_apply fun a ↦ (C₂.comm₀ a).trans <|
        (congrArg D'.ι₀.toAlgHom (he₀ a)).trans <| (C₁.comm₀ _).symm.trans <|
          congrArg C₁.e.toAlgHom <|
            (AffineTorsor.Hom.apply_id_twist hq.sq E.ι₀ hq.sq₀ q.ι₀_mem_ker ε₀ a).trans
              (AffineTorsor.Hom.id_twist_apply hq.sq E.ι₀ _ a).symm
    -- The form is determined by the comparison on the second chart.
    let δ₂ := δ - q.formsCech (ε₀, ε₁)
    have hδ₂ : δ' = δ₂ := AffineTorsor.Hom.twist_injective hq.sq E.ι₁
      (AffineTorsor.Hom.ext (AlgHom.ext fun a ↦ by
        refine ((AffineTorsor.Hom.id E.P).twist hq.sq
          (E.ι₀.mapForms q.ι₀_mem_ker ε₀)).bijective (fun _ ↦ rfl) |>.1
            ((C₁.e.bijective fun _ ↦ rfl).1 ?_)
        rw [← key ε₀ ε₁ δ₂ (Subtype.ext (sub_sub_cancel _ _)) a, C₁.comm₁, ← he₁, ← C₂.comm₁, he]
        rfl))
    exact ⟨(ε₀, ε₁), Subtype.ext (by rw [hδ₂]; exact (sub_sub_cancel _ _).symm)⟩
  · rintro ⟨⟨ε₀, ε₁⟩, he⟩
    refine ⟨⟨C₁.e₀.comp ((AffineTorsor.Hom.id E.P₀).twist hq.sq₀ ε₀) fun _ ↦ rfl,
      C₁.e₁.comp ((AffineTorsor.Hom.id E.P₁).twist hq.sq₁ ε₁) fun _ ↦ rfl,
      C₁.e.comp ((AffineTorsor.Hom.id E.P).twist hq.sq (E.ι₀.mapForms q.ι₀_mem_ker ε₀))
        fun _ ↦ rfl, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩⟩
    · exact (C₁.proj₀ _).trans ((RingHom.sub_mem_ker_iff _).1
        ((AffineTorsor.Hom.id E.P₀).twist_apply_sub_mem hq.sq₀ ε₀ a))
    · exact (C₁.proj₁ _).trans ((RingHom.sub_mem_ker_iff _).1
        ((AffineTorsor.Hom.id E.P₁).twist_apply_sub_mem hq.sq₁ ε₁ a))
    · exact (congrArg C₁.e.toAlgHom <| (AffineTorsor.Hom.id_twist_apply hq.sq E.ι₀ _ a).trans
        (AffineTorsor.Hom.apply_id_twist hq.sq E.ι₀ hq.sq₀ q.ι₀_mem_ker ε₀ a).symm).trans
          (C₁.comm₀ _)
    · exact (congrArg C₁.e.toAlgHom (key ε₀ ε₁ δ' he.symm a).symm).trans (C₁.comm₁ _)

/-- Two lifts are isomorphic over `D` exactly when their classes differ by a Čech difference. -/
theorem exists_hom_iff {q'' : Hom f D'' D} (h : q.HasClass hq q' δ)
    (h' : q.HasClass hq q'' δ') :
    (∃ d : Hom (AlgHom.id k R') D' D'', (∀ a, q''.map₀ (d.map₀ a) = q'.map₀ a) ∧
      ∀ a, q''.map₁ (d.map₁ a) = q'.map₁ a) ↔ δ - δ' ∈ LinearMap.range q.formsCech := by
  refine ⟨fun ⟨d, hd₀, hd₁⟩ ↦ ?_, fun hδ ↦ ?_⟩
  · obtain ⟨C₁⟩ := h
    have : q.HasClass hq q'' δ :=
      ⟨⟨(d.hom₀.copy (χ := AlgHom.id k _) fun b ↦ by simp).comp C₁.e₀ fun _ ↦ rfl,
        (d.hom₁.copy (χ := AlgHom.id k _) fun b ↦ by simp).comp C₁.e₁ fun _ ↦ rfl,
        (d.homOverlap.copy (χ := AlgHom.id k _) fun b ↦ by simp).comp C₁.e fun _ ↦ rfl,
        fun a ↦ (hd₀ _).trans (C₁.proj₀ a), fun a ↦ (hd₁ _).trans (C₁.proj₁ a),
        fun a ↦ (congrArg d.map (C₁.comm₀ a)).trans (d.map_ι₀ _),
        fun a ↦ (congrArg d.map (C₁.comm₁ a)).trans (d.map_ι₁ _)⟩⟩
    exact this.iff_sub_mem_range.1 h'
  · obtain ⟨C₁⟩ := h.iff_sub_mem_range.2 hδ
    obtain ⟨C₂⟩ := h'
    let d₀ := (C₂.e₀.comp (C₁.e₀.inv fun _ ↦ rfl) (χ := AlgHom.id k _) fun _ ↦ rfl).copy
      (χ := Algebra.TensorProduct.map (AlgHom.id k R') (AlgHom.id k C.A₀)) fun b ↦ by simp
    let d₁ := (C₂.e₁.comp (C₁.e₁.inv fun _ ↦ rfl) (χ := AlgHom.id k _) fun _ ↦ rfl).copy
      (χ := Algebra.TensorProduct.map (AlgHom.id k R') (AlgHom.id k C.A₁)) fun b ↦ by simp
    let d := (C₂.e.comp (C₁.e.inv fun _ ↦ rfl) (χ := AlgHom.id k _) fun _ ↦ rfl).copy
      (χ := Algebra.TensorProduct.map (AlgHom.id k R') (AlgHom.id k C.A)) fun b ↦ by simp
    refine ⟨⟨d₀.toAlgHom, d₁.toAlgHom, d.toAlgHom, d₀.map_algebraMap, d₁.map_algebraMap,
      d.map_algebraMap, d₀.isEquivariant, d₁.isEquivariant, d.isEquivariant,
      AlgHom.ext fun a ↦ ?_, AlgHom.ext fun a ↦ ?_⟩, fun a ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := (C₁.e₀.bijective fun _ ↦ rfl).2 a
      show C₂.e.toAlgHom ((C₁.e.inv fun _ ↦ rfl).toAlgHom (D'.ι₀.toAlgHom (C₁.e₀.toAlgHom z))) =
        D''.ι₀.toAlgHom (C₂.e₀.toAlgHom ((C₁.e₀.inv fun _ ↦ rfl).toAlgHom (C₁.e₀.toAlgHom z)))
      rw [← C₁.comm₀]
      exact (congrArg C₂.e.toAlgHom (C₁.e.inv_apply_apply (fun _ ↦ rfl) _)).trans
        ((C₂.comm₀ z).trans (congrArg (fun x ↦ D''.ι₀.toAlgHom (C₂.e₀.toAlgHom x))
          (C₁.e₀.inv_apply_apply (fun _ ↦ rfl) z)).symm)
    · obtain ⟨z, rfl⟩ := (C₁.e₁.bijective fun _ ↦ rfl).2 a
      show C₂.e.toAlgHom ((C₁.e.inv fun _ ↦ rfl).toAlgHom (D'.ι₁.toAlgHom (C₁.e₁.toAlgHom z))) =
        D''.ι₁.toAlgHom (C₂.e₁.toAlgHom ((C₁.e₁.inv fun _ ↦ rfl).toAlgHom (C₁.e₁.toAlgHom z)))
      rw [← C₁.comm₁]
      exact (congrArg C₂.e.toAlgHom (C₁.e.inv_apply_apply (fun _ ↦ rfl) _)).trans
        ((C₂.comm₁ z).trans (congrArg (fun x ↦ D''.ι₁.toAlgHom (C₂.e₁.toAlgHom x))
          (C₁.e₁.inv_apply_apply (fun _ ↦ rfl) z)).symm)
    · obtain ⟨z, rfl⟩ := (C₁.e₀.bijective fun _ ↦ rfl).2 a
      exact (congrArg (fun x ↦ q''.map₀ (C₂.e₀.toAlgHom x))
        (C₁.e₀.inv_apply_apply (fun _ ↦ rfl) z)).trans ((C₂.proj₀ z).trans (C₁.proj₀ z).symm)
    · obtain ⟨z, rfl⟩ := (C₁.e₁.bijective fun _ ↦ rfl).2 a
      exact (congrArg (fun x ↦ q''.map₁ (C₂.e₁.toAlgHom x))
        (C₁.e₁.inv_apply_apply (fun _ ↦ rfl) z)).trans ((C₂.proj₁ z).trans (C₁.proj₁ z).symm)

section Map

variable {g : R' →ₐ[k] R''} {f' : R'' →ₐ[k] R} {E' D₂ : TwoChartTorsor H C R''}
  {p : Hom f' E' D} {q₂ : Hom f' D₂ D} {c : Hom g E E'}

/-- A map of lifts carries the kernels to the kernels. -/
theorem map_mem_ker (hc : ∀ a, p.map (c.map a) = q.map a) :
    ∀ i ∈ q.homOverlap.ker, c.homOverlap.toAlgHom i ∈ p.homOverlap.ker :=
  fun i hi ↦ (hc i).trans hi

/-- Functoriality: along a map `c` of reference lifts and a map `d` of lifts over `D` the class
is carried by `c`. -/
theorem map {hp : p.IsSquareZero} (h : q.HasClass hq q' δ) (d : Hom g D' D₂)
    (hc₀ : ∀ a, p.map₀ (c.map₀ a) = q.map₀ a) (hc₁ : ∀ a, p.map₁ (c.map₁ a) = q.map₁ a)
    (hc : ∀ a, p.map (c.map a) = q.map a)
    (hd₀ : ∀ a, q₂.map₀ (d.map₀ a) = q'.map₀ a) (hd₁ : ∀ a, q₂.map₁ (d.map₁ a) = q'.map₁ a) :
    p.HasClass hp q₂ (c.homOverlap.mapForms (map_mem_ker hc) δ) := by
  obtain ⟨C₁⟩ := h
  let e₀ := c.hom₀.extend (χ := AlgHom.id k _) (fun _ ↦ rfl) (d.hom₀.comp C₁.e₀ fun _ ↦ rfl)
  let e₁ := c.hom₁.extend (χ := AlgHom.id k _) (fun _ ↦ rfl) (d.hom₁.comp C₁.e₁ fun _ ↦ rfl)
  let e := c.homOverlap.extend (χ := AlgHom.id k _) (fun _ ↦ rfl)
    (d.homOverlap.comp C₁.e fun _ ↦ rfl)
  have a₀ : ∀ a, e₀.toAlgHom (c.map₀ a) = d.map₀ (C₁.e₀.toAlgHom a) :=
    AffineTorsor.Hom.extend_apply _ _ _
  have a₁ : ∀ a, e₁.toAlgHom (c.map₁ a) = d.map₁ (C₁.e₁.toAlgHom a) :=
    AffineTorsor.Hom.extend_apply _ _ _
  have a₂ : ∀ a, e.toAlgHom (c.map a) = d.map (C₁.e.toAlgHom a) :=
    AffineTorsor.Hom.extend_apply _ _ _
  have p₀ : q₂.hom₀.comp e₀ (χ := Algebra.TensorProduct.map f' (AlgHom.id k C.A₀))
      (fun _ ↦ rfl) = p.hom₀ :=
    c.hom₀.ext_of_apply fun a ↦ (congrArg q₂.map₀ (a₀ a)).trans
      ((hd₀ _).trans ((C₁.proj₀ a).trans (hc₀ a).symm))
  have p₁ : q₂.hom₁.comp e₁ (χ := Algebra.TensorProduct.map f' (AlgHom.id k C.A₁))
      (fun _ ↦ rfl) = p.hom₁ :=
    c.hom₁.ext_of_apply fun a ↦ (congrArg q₂.map₁ (a₁ a)).trans
      ((hd₁ _).trans ((C₁.proj₁ a).trans (hc₁ a).symm))
  have s₀ : e.comp E'.ι₀ (χ := (C.res₀ R'').restrictScalars k) (fun _ ↦ rfl) =
      D₂.ι₀.comp e₀ (fun _ ↦ rfl) :=
    c.hom₀.ext_of_apply fun a ↦ (congrArg e.toAlgHom (c.map_ι₀ a).symm).trans <| (a₂ _).trans <|
      (congrArg d.map (C₁.comm₀ a)).trans <| (d.map_ι₀ _).trans <|
        (congrArg D₂.ι₀.toAlgHom (a₀ a)).symm
  have s₁ : e.comp (E'.ι₁.twist hp.sq (c.homOverlap.mapForms (map_mem_ker hc) δ))
        (χ := (C.res₁ R'').restrictScalars k) (fun _ ↦ rfl) =
      D₂.ι₁.comp e₁ (fun _ ↦ rfl) :=
    c.hom₁.ext_of_apply fun a ↦ by
      have hb := fun b ↦ TwoChartTorsor.map_res C.i₁ g b
      have e' : c.homOverlap.comp E.ι₁ (χ := (Algebra.TensorProduct.map g (AlgHom.id k C.A)).comp
          ((C.res₁ R').restrictScalars k)) (fun _ ↦ rfl) = E'.ι₁.comp c.hom₁ hb :=
        AffineTorsor.Hom.ext (AlgHom.ext c.map_ι₁)
      have ht : (E'.ι₁.twist hp.sq (c.homOverlap.mapForms (map_mem_ker hc) δ)).toAlgHom
          (c.map₁ a) = c.map ((E.ι₁.twist hq.sq δ).toAlgHom a) := by
        refine (E'.ι₁.twist_apply_comp c.hom₁ hp.sq (χ' := (Algebra.TensorProduct.map g
            (AlgHom.id k C.A)).comp ((C.res₁ R').restrictScalars k)) hb _ a).trans ?_
        rw [← e']
        exact (AffineTorsor.Hom.apply_twist hq.sq c.homOverlap E.ι₁ hp.sq (map_mem_ker hc) _
          δ a).symm
      exact (congrArg e.toAlgHom ht).trans <| (a₂ _).trans <|
        (congrArg d.map (C₁.comm₁ a)).trans <| (d.map_ι₁ _).trans <|
          (congrArg D₂.ι₁.toAlgHom (a₁ a)).symm
  exact ⟨⟨e₀, e₁, e, fun a ↦ DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom p₀) a,
    fun a ↦ DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom p₁) a,
    fun a ↦ DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom s₀) a,
    fun a ↦ DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom s₁) a⟩⟩

end Map

end HasClass

/-- An automorphism of a lift lies over `D`. -/
def IsOver (q : Hom f E D) (d : Hom (AlgHom.id k R') E E) : Prop :=
  (∀ a, q.map₀ (d.map₀ a) = q.map₀ a) ∧ ∀ a, q.map₁ (d.map₁ a) = q.map₁ a

variable (hq) in
/-- The automorphism of `E` given by forms on the charts with equal restrictions. -/
def autOfForms (ε : LinearMap.ker q.formsCech) : Hom (AlgHom.id k R') E E where
  map₀ := ((AffineTorsor.Hom.id E.P₀).twist hq.sq₀ ε.1.1).toAlgHom
  map₁ := ((AffineTorsor.Hom.id E.P₁).twist hq.sq₁ ε.1.2).toAlgHom
  map := ((AffineTorsor.Hom.id E.P).twist hq.sq (E.ι₀.mapForms q.ι₀_mem_ker ε.1.1)).toAlgHom
  map_algebraMap₀ b := (AffineTorsor.Hom.map_algebraMap _ b).trans (by simp)
  map_algebraMap₁ b := (AffineTorsor.Hom.map_algebraMap _ b).trans (by simp)
  map_algebraMap b := (AffineTorsor.Hom.map_algebraMap _ b).trans (by simp)
  isEquivariant₀ := AffineTorsor.Hom.isEquivariant _
  isEquivariant₁ := AffineTorsor.Hom.isEquivariant _
  isEquivariant := AffineTorsor.Hom.isEquivariant _
  comm₀ := AlgHom.ext fun a ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AffineTorsor.Hom.id_twist_apply,
      AffineTorsor.Hom.apply_id_twist hq.sq E.ι₀ hq.sq₀ q.ι₀_mem_ker]
  comm₁ := AlgHom.ext fun a ↦ by
    have h : E.ι₀.mapForms q.ι₀_mem_ker ε.1.1 = E.ι₁.mapForms q.ι₁_mem_ker ε.1.2 :=
      sub_eq_zero.1 (LinearMap.mem_ker.1 ε.2)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AffineTorsor.Hom.id_twist_apply,
      AffineTorsor.Hom.apply_id_twist hq.sq E.ι₁ hq.sq₁ q.ι₁_mem_ker, h]

/-- The automorphism of forms lies over `D`. -/
theorem isOver_autOfForms (ε : LinearMap.ker q.formsCech) : q.IsOver (autOfForms hq ε) :=
  ⟨fun a ↦ (RingHom.sub_mem_ker_iff _).1
      ((AffineTorsor.Hom.id E.P₀).twist_apply_sub_mem hq.sq₀ ε.1.1 a),
    fun a ↦ (RingHom.sub_mem_ker_iff _).1
      ((AffineTorsor.Hom.id E.P₁).twist_apply_sub_mem hq.sq₁ ε.1.2 a)⟩

variable (hq) in
/-- Every automorphism of `E` over `D` comes from exactly one pair of forms. -/
theorem existsUnique_autOfForms (d : Hom (AlgHom.id k R') E E) (hd : q.IsOver d) :
    ∃! ε : LinearMap.ker q.formsCech, autOfForms hq ε = d := by
  obtain ⟨ε₀, hε₀, -⟩ := (AffineTorsor.Hom.id E.P₀).existsUnique_twist hq.sq₀
    (d.hom₀.copy fun b ↦ by simp) fun a ↦ (RingHom.sub_mem_ker_iff _).2 (hd.1 a)
  obtain ⟨ε₁, hε₁, -⟩ := (AffineTorsor.Hom.id E.P₁).existsUnique_twist hq.sq₁
    (d.hom₁.copy fun b ↦ by simp) fun a ↦ (RingHom.sub_mem_ker_iff _).2 (hd.2 a)
  have hd₀ : ((AffineTorsor.Hom.id E.P₀).twist hq.sq₀ ε₀).toAlgHom = d.map₀ :=
    congrArg AffineTorsor.Hom.toAlgHom hε₀
  have hd₁ : ((AffineTorsor.Hom.id E.P₁).twist hq.sq₁ ε₁).toAlgHom = d.map₁ :=
    congrArg AffineTorsor.Hom.toAlgHom hε₁
  have hh : d.homOverlap.copy (χ := AlgHom.id k _) (fun b ↦ by simp) =
      (AffineTorsor.Hom.id E.P).twist hq.sq (E.ι₀.mapForms q.ι₀_mem_ker ε₀) :=
    E.ι₀.ext_of_apply fun a ↦ (d.map_ι₀ a).trans <|
      (congrArg E.ι₀.toAlgHom (DFunLike.congr_fun hd₀ a).symm).trans <|
        (AffineTorsor.Hom.apply_id_twist hq.sq E.ι₀ hq.sq₀ q.ι₀_mem_ker ε₀ a).trans
          (AffineTorsor.Hom.id_twist_apply hq.sq E.ι₀ _ a).symm
  have hker : q.formsCech (ε₀, ε₁) = 0 := by
    refine sub_eq_zero.2 (AffineTorsor.Hom.twist_injective hq.sq E.ι₁
      (AffineTorsor.Hom.ext (AlgHom.ext fun a ↦ ?_)))
    rw [← AffineTorsor.Hom.id_twist_apply hq.sq, ← hh]
    exact (d.map_ι₁ a).trans <| (congrArg E.ι₁.toAlgHom (DFunLike.congr_fun hd₁ a).symm).trans
      (AffineTorsor.Hom.apply_id_twist hq.sq E.ι₁ hq.sq₁ q.ι₁_mem_ker ε₁ a)
  refine ⟨⟨(ε₀, ε₁), hker⟩,
    Hom.ext hd₀ hd₁ (congrArg AffineTorsor.Hom.toAlgHom hh).symm,
    fun ε h ↦ Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact AffineTorsor.Hom.twist_injective hq.sq₀ _
      (AffineTorsor.Hom.ext ((congrArg Hom.map₀ h).trans hd₀.symm))
  · exact AffineTorsor.Hom.twist_injective hq.sq₁ _
      (AffineTorsor.Hom.ext ((congrArg Hom.map₁ h).trans hd₁.symm))

variable (hq) in
/-- The automorphisms of `E` over `D` are the kernel of the Čech difference. -/
def autEquiv : LinearMap.ker q.formsCech ≃ {d : Hom (AlgHom.id k R') E E // q.IsOver d} :=
  Equiv.ofBijective (fun ε ↦ ⟨autOfForms hq ε, isOver_autOfForms ε⟩)
    ⟨fun ε ε' h ↦ (existsUnique_autOfForms hq _ (isOver_autOfForms ε')).unique
        (congrArg Subtype.val h) rfl,
      fun d ↦ ((existsUnique_autOfForms hq d.1 d.2).exists).imp fun _ h ↦ Subtype.ext h⟩

variable (hq) in
/-- The sum of forms goes to the composition of automorphisms. -/
theorem autOfForms_add (ε ε' : LinearMap.ker q.formsCech) :
    (autOfForms hq (ε + ε')).map₀ = (autOfForms hq ε).map₀.comp (autOfForms hq ε').map₀ ∧
    (autOfForms hq (ε + ε')).map₁ = (autOfForms hq ε).map₁.comp (autOfForms hq ε').map₁ ∧
    (autOfForms hq (ε + ε')).map = (autOfForms hq ε).map.comp (autOfForms hq ε').map := by
  refine ⟨AlgHom.ext fun a ↦ ?_, AlgHom.ext fun a ↦ ?_, AlgHom.ext fun a ↦ ?_⟩
  · exact (AffineTorsor.Hom.twist_apply_id_twist hq.sq₀ (AffineTorsor.Hom.id E.P₀) hq.sq₀
      q.hom₀.isStable_ker (fun i hi ↦ hi) ε.1.1 ε'.1.1 a).symm
  · exact (AffineTorsor.Hom.twist_apply_id_twist hq.sq₁ (AffineTorsor.Hom.id E.P₁) hq.sq₁
      q.hom₁.isStable_ker (fun i hi ↦ hi) ε.1.2 ε'.1.2 a).symm
  · refine Eq.trans ?_ (AffineTorsor.Hom.twist_apply_id_twist hq.sq (AffineTorsor.Hom.id E.P) hq.sq
      q.homOverlap.isStable_ker (fun i hi ↦ hi) (E.ι₀.mapForms q.ι₀_mem_ker ε.1.1)
      (E.ι₀.mapForms q.ι₀_mem_ker ε'.1.1) a).symm
    refine congrArg (fun δ ↦ ((AffineTorsor.Hom.id E.P).twist hq.sq δ).toAlgHom a) ?_
    exact map_add (E.ι₀.mapForms q.ι₀_mem_ker) ε.1.1 ε'.1.1

end ClassicalLanglands.BunG.TwoChartTorsor.Hom
