/-
The diagonal of a family with an étale coordinate.
-/
import Canon.Lemmas.ClassicalLanglands.Mukai.Seesaw
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.Finite

/-!
# The diagonal of a family with an étale coordinate

Let `X` be separated over `Spec A` and `V` an affine open subset of `X` with a function `T` that is
étale over the affine line over `A`.  The fibre product of `X` and `V` over `A` is a family over `V`
with a section, the graph of the inclusion of `V`.  Near the graph the difference of the two copies
of `T` vanishes on the graph alone.

## Main definitions

* `AlgebraicGeometry.IsAffineOpen.graph`: the graph.
* `AlgebraicGeometry.IsAffineOpen.fibrePoint`: its point in a fibre.

## Main results

* `Algebra.FormallyUnramified.exists_sub_mul_mem_span`: the ideal of the diagonal.
* `AlgebraicGeometry.IsAffineOpen.exists_cover`: the complement of the graph and a neighbourhood of
  the graph with its equation.
* `AlgebraicGeometry.IsAffineOpen.preimage_range_graph`: the graph in a fibre.
-/

open scoped TensorProduct Polynomial
open CategoryTheory TopologicalSpace

universe u

namespace Algebra.FormallyUnramified

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra R[X] S]
  [IsScalarTower R R[X] S]

/-- Let `S` be unramified over `R[X]`.  Near the diagonal the difference of the two copies of the
variable generates the ideal of the diagonal. -/
theorem exists_sub_mul_mem_span [FormallyUnramified R[X] S] [EssFiniteType R[X] S] :
    ∃ ν : S ⊗[R] S, TensorProduct.lmul' R ν = 1 ∧ ∀ s : S, (1 ⊗ₜ[R] s - s ⊗ₜ 1) * ν ∈
      Ideal.span {1 ⊗ₜ[R] algebraMap R[X] S .X - algebraMap R[X] S .X ⊗ₜ 1} := by
  let m := TensorProduct.mapOfCompatibleSMul R[X] R R[X] S S
  obtain ⟨ν, hν⟩ := TensorProduct.mapOfCompatibleSMul_surjective R[X] R R[X] S S (elem R[X] S)
  have h1 : ((TensorProduct.lmul' R[X]).comp m).restrictScalars R = TensorProduct.lmul' R := by
    ext <;> simp [m]
  refine ⟨ν, ?_, fun s => ?_⟩
  · rw [← h1]
    exact (congrArg (TensorProduct.lmul' R[X]) hν).trans lmul_elem
  have h2 : (1 ⊗ₜ[R] s - s ⊗ₜ 1) * ν ∈
      (_root_.TensorProduct.mapOfCompatibleSMul R[X] R R[X] S S).ker := by
    refine (map_mul m _ _).trans ?_
    rw [show m ν = _ from hν, map_sub]
    exact one_tmul_sub_tmul_one_mul_elem s
  rw [_root_.TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul] at h2
  refine Submodule.span_le (p := (Ideal.span {1 ⊗ₜ[R] algebraMap R[X] S .X -
    algebraMap R[X] S .X ⊗ₜ 1}).restrictScalars R[X]) |>.2 ?_ h2
  rintro _ ⟨p, a, b, rfl⟩
  have h3 : (p • a) ⊗ₜ[R] b - a ⊗ₜ[R] (p • b) =
      -((1 ⊗ₜ algebraMap R[X] S p - algebraMap R[X] S p ⊗ₜ 1) * a ⊗ₜ b) := by
    simp [sub_mul, Algebra.smul_def]
  rw [h3]
  refine neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_))
  have h4 (u : S →ₐ[R] S ⊗[R] S) : u (algebraMap R[X] S p) =
      (p.map (algebraMap R (S ⊗[R] S))).eval (u (algebraMap R[X] S .X)) := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact DFunLike.congr_fun (Polynomial.algHom_ext (by simp) :
      u.comp (IsScalarTower.toAlgHom R R[X] S) = Polynomial.aeval (u (algebraMap R[X] S .X))) p
  have h5 := Polynomial.sub_dvd_eval_sub ((1 : S) ⊗ₜ[R] algebraMap R[X] S .X)
    (algebraMap R[X] S .X ⊗ₜ 1) (p.map (algebraMap R (S ⊗[R] S)))
  exact (congrArg₂ (· - ·) (h4 TensorProduct.includeRight) (h4 TensorProduct.includeLeft)).symm ▸ h5

end Algebra.FormallyUnramified

namespace AlgebraicGeometry.IsAffineOpen

open Scheme.Modules (baseToSections baseToSections_eq_appLE appLE_baseToSections
  isAffineHom_of_isPullback_spec)

/-- Two maps from an affine scheme into an affine open set agree if they have the same effect on
functions. -/
theorem hom_ext {X Y : Scheme.{u}} [IsAffine Y] {V : X.Opens} (hV : IsAffineOpen V) {p q : Y ⟶ X}
    (hp : ⊤ ≤ p ⁻¹ᵁ V) (hq : ⊤ ≤ q ⁻¹ᵁ V) (h : p.appLE V ⊤ hp = q.appLE V ⊤ hq) : p = q := by
  have h1 := hV.SpecMap_appLE_fromSpec p (isAffineOpen_top Y) hp
  have h2 := hV.SpecMap_appLE_fromSpec q (isAffineOpen_top Y) hq
  rw [h, h2, IsAffineOpen.fromSpec_top, cancel_epi] at h1
  exact h1.symm

variable {A : CommRingCat.{u}} {X X' : Scheme.{u}} {f : X ⟶ Spec A} {V : X.Opens}
  (hV : IsAffineOpen V)

/-- The functions on an affine open set `V`, on a scheme over `V`. -/
theorem comp_fromSpec_appLE {Y : Scheme.{u}} {q : Y ⟶ Spec Γ(X, V)} {p : Y ⟶ X}
    (hq : q ≫ hV.fromSpec = p) {W : Y.Opens} (e : W ≤ p ⁻¹ᵁ V) :
    p.appLE V W e = baseToSections q W := by
  subst hq
  have h : hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X, V)).inv := by
    rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
      Subsingleton.elim (_ ≫ _) (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id]
  rw [baseToSections_eq_appLE, ← h]
  exact (Scheme.Hom.appLE_comp_appLE q hV.fromSpec V ⊤ W _ _).symm

/-- The structure map of an affine open set. -/
theorem fromSpec_comp_eq : hV.fromSpec ≫ f = Spec.map (baseToSections f V) := by
  rw [baseToSections_eq_appLE, Spec.map_comp,
    ← (isAffineOpen_top (Spec A)).SpecMap_appLE_fromSpec f hV le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv]

variable {g : X' ⟶ X} {f' : X' ⟶ Spec Γ(X, V)}
  (h : IsPullback g f' f (Spec.map (baseToSections f V)))

/-- The **graph** of the inclusion of an affine open set. -/
noncomputable def graph : Spec Γ(X, V) ⟶ X' :=
  h.lift hV.fromSpec (𝟙 _) (by rw [hV.fromSpec_comp_eq, Category.id_comp])

@[reassoc]
theorem graph_fst : hV.graph h ≫ g = hV.fromSpec :=
  h.lift_fst _ _ _

/-- The graph is a section of the projection to `V`. -/
@[reassoc]
theorem graph_snd : hV.graph h ≫ f' = 𝟙 _ :=
  h.lift_snd _ _ _

theorem isClosed_range_graph [IsSeparated f] : IsClosed (Set.range (hV.graph h)) := by
  have : IsSeparated f' := MorphismProperty.of_isPullback h ‹_›
  have : IsClosedImmersion (hV.graph h ≫ f') := hV.graph_snd h ▸ inferInstance
  have : IsClosedImmersion (hV.graph h) := .of_comp _ f'
  exact (hV.graph h).isClosedEmbedding.isClosed_range

/-- Near the graph the difference of the two copies of the coordinate vanishes on the graph
alone. -/
theorem exists_range_graph_subset {T : Γ(X, V)}
    (hT : (Polynomial.eval₂RingHom (baseToSections f V).hom T).Etale) :
    ∃ U : X'.Opens, IsAffineOpen U ∧ U ≤ g ⁻¹ᵁ V ∧ Set.range (hV.graph h) ⊆ U ∧
      ∀ x ∈ U, x ∉ X'.basicOpen (g.app V T - baseToSections f' (g ⁻¹ᵁ V) T) →
        x ∈ Set.range (hV.graph h) := by
  let _ : Algebra A Γ(X, V) := (baseToSections f V).hom.toAlgebra
  let _ : Algebra A[X] Γ(X, V) := (Polynomial.eval₂RingHom (baseToSections f V).hom T).toAlgebra
  have : IsScalarTower A A[X] Γ(X, V) :=
    .of_algebraMap_eq fun a => (Polynomial.eval₂_C (baseToSections f V).hom T).symm
  have : Algebra.Etale A[X] Γ(X, V) := hT
  obtain ⟨ν, hν, hs⟩ := Algebra.FormallyUnramified.exists_sub_mul_mem_span A Γ(X, V)
  let _ : Algebra A Γ(X', g ⁻¹ᵁ V) := (baseToSections f V ≫ g.app V).hom.toAlgebra
  let u₁ : Γ(X, V) →ₐ[A] Γ(X', g ⁻¹ᵁ V) := { (g.app V).hom with commutes' := fun _ => rfl }
  let u₂ : Γ(X, V) →ₐ[A] Γ(X', g ⁻¹ᵁ V) :=
    { (baseToSections f' (g ⁻¹ᵁ V)).hom with
      commutes' := fun a => (appLE_baseToSections f f' g h.w le_rfl a).symm.trans
        congr($(g.app_eq_appLE) _).symm }
  let ψ : Γ(X, V) ⊗[A] Γ(X, V) →ₐ[A] Γ(X', g ⁻¹ᵁ V) := Algebra.TensorProduct.productMap u₂ u₁
  have := isAffineHom_of_isPullback_spec h
  let δ := hV.graph h
  have hδg : δ ≫ g = hV.fromSpec := hV.graph_fst h
  have hδf : δ ≫ f' = 𝟙 _ := hV.graph_snd h
  refine ⟨X'.basicOpen (ψ ν), (hV.preimage g).basicOpen _, X'.basicOpen_le _, ?_, ?_⟩
  · have hδ : ⊤ ≤ δ ⁻¹ᵁ g ⁻¹ᵁ V := by
      rw [← Scheme.Hom.comp_preimage, hδg, hV.fromSpec_preimage_self]
    have h1 (t : Γ(X, V) ⊗[A] Γ(X, V)) : δ.appLE _ ⊤ hδ (ψ t) =
        baseToSections (𝟙 _) ⊤ (Algebra.TensorProduct.lmul' A t) := by
      induction t with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b =>
        have h3 := appLE_baseToSections f' (𝟙 _) δ (φ := 𝟙 _) (by rw [hδf, Spec.map_id]; simp) hδ a
        have h4 : g.app V ≫ δ.appLE _ ⊤ hδ = baseToSections (𝟙 _) ⊤ :=
          (Scheme.Hom.comp_appLE δ g V ⊤ hδ).symm.trans
            (hV.comp_fromSpec_appLE ((Category.id_comp _).trans hδg.symm) _)
        rw [Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
        exact (map_mul _ _ _).trans (congrArg₂ (· * ·) h3 (ConcreteCategory.congr_hom h4 b))
    have h2 : δ ⁻¹ᵁ X'.basicOpen (ψ ν) = ⊤ := by
      have := Scheme.basicOpen_appLE δ ⊤ (g ⁻¹ᵁ V) hδ (ψ ν)
      rw [h1, hν, map_one, Scheme.basicOpen_one, top_inf_eq] at this
      exact this.symm
    rintro _ ⟨y, rfl⟩
    exact h2.ge (Set.mem_univ y)
  · intro x hx hx'
    let p := X'.fromSpecResidueField x
    have hp' (y) : p y = x := Scheme.fromSpecResidueField_apply x y
    have hp : ⊤ ≤ p ⁻¹ᵁ g ⁻¹ᵁ V := fun y _ => by
      show p y ∈ g ⁻¹ᵁ V
      rw [hp']
      exact X'.basicOpen_le _ hx
    let ev := p.appLE (g ⁻¹ᵁ V) ⊤ hp ≫ (Scheme.ΓSpecIso (X'.residueField x)).hom
    let y : PrimeSpectrum (X'.residueField x) := ⊥
    have h1 (a : Γ(X', g ⁻¹ᵁ V)) : x ∈ X'.basicOpen a ↔ ev a ≠ 0 := by
      have h3 : y ∈ _ ↔ y ∈ _ := iff_of_eq (congrArg (y ∈ ·)
        (Scheme.basicOpen_appLE p ⊤ (g ⁻¹ᵁ V) hp a))
      rw [basicOpen_eq_of_affine', top_inf_eq] at h3
      exact (iff_of_eq (congrArg (· ∈ X'.basicOpen a) (hp' y))).symm.trans h3.symm
    have h2 (s : Γ(X, V)) : ev (g.app V s) = ev (baseToSections f' (g ⁻¹ᵁ V) s) := by
      have h4 (s : Γ(X, V)) : ev (ψ (1 ⊗ₜ s - s ⊗ₜ 1)) =
          ev (g.app V s) - ev (baseToSections f' (g ⁻¹ᵁ V) s) := by
        rw [map_sub, map_sub]
        simp only [ψ, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul]
        rfl
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hs s)
      have h5 := congrArg (fun t => ev (ψ t)) hc
      have hX : algebraMap A[X] Γ(X, V) .X = T := Polynomial.eval₂_X (baseToSections f V).hom T
      have hT' := not_not.1 (mt (h1 _).2 hx')
      simp only [map_mul, h4, hX] at h5
      rw [← map_sub, hT', mul_zero, eq_comm, mul_eq_zero, or_iff_left ((h1 _).1 hx)] at h5
      exact sub_eq_zero.1 h5
    have h3 : p = (p ≫ f') ≫ δ := by
      refine h.hom_ext ?_ (by rw [Category.assoc, hδf, Category.comp_id])
      rw [Category.assoc, hδg]
      refine hV.hom_ext hp (by rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]; rfl) ?_
      rw [hV.comp_fromSpec_appLE rfl]
      refine (Scheme.Hom.comp_appLE p g V ⊤ hp).trans ?_
      ext s
      have h4 := appLE_baseToSections f' (p ≫ f') p (φ := 𝟙 _) (by rw [Spec.map_id]; simp) hp s
      refine Eq.trans ?_ h4
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (X'.residueField x)).hom).1 (h2 s)
    exact ⟨f' x, by rw [← hp' y]; exact congr($h3 y).symm⟩

/-- **The complement of the graph and a neighbourhood of the graph** cover the family.  On their
intersection the difference of the two copies of the coordinate has no zero. -/
theorem exists_cover [IsSeparated f] {T : Γ(X, V)}
    (hT : (Polynomial.eval₂RingHom (baseToSections f V).hom T).Etale) :
    ∃ U₀ U₁ : X'.Opens, U₀ ⊔ U₁ = ⊤ ∧ (U₀ : Set X') = (Set.range (hV.graph h))ᶜ ∧
      IsAffineOpen U₁ ∧ U₁ ≤ g ⁻¹ᵁ V ∧
      U₀ ⊓ U₁ ≤ X'.basicOpen (g.app V T - baseToSections f' (g ⁻¹ᵁ V) T) := by
  obtain ⟨U, hU, hUV, hsub, hmem⟩ := hV.exists_range_graph_subset h hT
  refine ⟨⟨_, (hV.isClosed_range_graph h).isOpen_compl⟩, U, ?_, rfl, hU, hUV, fun x hx => ?_⟩
  · exact eq_top_iff.2 fun x _ => (em (x ∈ Set.range (hV.graph h))).elim
      (fun hx => Or.inr (hsub hx)) Or.inl
  · exact not_not.1 fun hx' => hx.1 (hmem x hx.2 hx')

variable {K : CommRingCat.{u}} {y : Γ(X, V) ⟶ K} {F : Scheme.{u}} {i : F ⟶ X'} {r : F ⟶ Spec K}
  (H : IsPullback i r f' (Spec.map y))

/-- The point of the fibre over a point of `V` on the graph. -/
noncomputable def fibrePoint : Spec K ⟶ F :=
  H.lift (Spec.map y ≫ hV.graph h) (𝟙 _)
    (by rw [Category.assoc, hV.graph_snd, Category.comp_id, Category.id_comp])

/-- The graph meets the fibre over a point of `V` in this point alone. -/
theorem preimage_range_graph : i ⁻¹' Set.range (hV.graph h) = Set.range (hV.fibrePoint h H) := by
  have h1 : hV.fibrePoint h H ≫ r = 𝟙 _ := H.lift_snd _ _ _
  have h2 : IsPullback (hV.fibrePoint h H) (Spec.map y) i (hV.graph h) :=
    .of_right (by rw [h1, hV.graph_snd]; exact .of_id_fst) (H.lift_fst _ _ _) H.flip
  rw [← h2.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (h2.isoPullback.hom.surjective).range_eq, Set.image_univ, Scheme.Pullback.range_fst]

end AlgebraicGeometry.IsAffineOpen
