import Canon.Lemmas.DerivedGeometry.RanContractible.AdditiveEqualiser
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientDomain
import Canon.Lemmas.DerivedGeometry.RanContractible.Fibre
import Canon.Lemmas.DerivedGeometry.ReducedPoints.Algebra
import Mathlib.RingTheory.Lasker

/-!
# Families on reduced points are determined on domains

An algebra of finite type embeds in finitely many algebras each of which retracts with nilpotent
kernel onto a domain of finite type, so a natural family on points in reduced quotients which is
constant on domains is constant.

## Main results

* `DerivedGeometry.RanContractible.tensorWith`: `V ↦ V ⊗ W`.
* `DerivedGeometry.RanContractible.reduction`: `A ↦ A ⧸ nilradical A`.
* `DerivedGeometry.RanContractible.eq_unit_of_forall_isDomain`: constancy on domains suffices.
-/

universe u

open CategoryTheory Limits TensorProduct

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k]

/-- `V ↦ V ⊗ W` on small modules. -/
def tensorWith (W : ModuleCat.{u + 1} k) : ModuleCat.{u} k ⥤ ModuleCat.{u + 1} k where
  obj V := ModuleCat.of k (V ⊗[k] W)
  map f := ModuleCat.ofHom (LinearMap.rTensor W f.hom)
  map_id V := ModuleCat.hom_ext (LinearMap.rTensor_id W V)
  map_comp f g := ModuleCat.hom_ext (LinearMap.rTensor_comp W g.hom f.hom)

instance (W : ModuleCat.{u + 1} k) : (tensorWith W).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.rTensor_add W f.hom g.hom)

variable (k) in
/-- The reduced quotient of a finitely generated algebra. -/
def reduction : Algebras k ⥤ CommAlgCat.{u} k where
  obj A := CommAlgCat.of k (A.1 ⧸ nilradical A.1)
  map f := CommAlgCat.ofHom (ReducedPoints.map f.hom.hom)
  map_id _ := CommAlgCat.hom_ext ReducedPoints.map_id
  map_comp f g := CommAlgCat.hom_ext (ReducedPoints.map_comp g.hom.hom f.hom.hom)

/-- A retraction with nilpotent kernel is inverse on reduced quotients to its section. -/
theorem reduction_map_retraction {A B : Algebras k} (r : A ⟶ B) (σ : B ⟶ A) (hσ : σ ≫ r = 𝟙 B)
    (hr : ∀ a, r.hom.hom a = 0 → IsNilpotent a) :
    (reduction k).map r ≫ (reduction k).map σ = 𝟙 _ := by
  refine CommAlgCat.hom_ext (ReducedPoints.comp_mk_injective (AlgHom.ext fun a => ?_))
  refine Ideal.Quotient.eq.2 (mem_nilradical.2 (hr _ ?_))
  rw [map_sub, sub_eq_zero]
  exact congr(($hσ).hom.hom (r.hom.hom a))

/-- A natural family on the points in reduced quotients which is constant on domains is
constant. -/
theorem eq_unit_of_forall_isDomain [CharZero k] (H : CommAlgCat.{u} k ⥤ Type u)
    (Φ : ModuleCat.{u + 1} k ⥤ AddCommGrpCat.{u + 1}) [Φ.Additive] (W : ModuleCat.{u + 1} k)
    (q : ∀ a : Points (reduction k ⋙ H), Φ.obj ((coeff.obj W).obj a.1))
    (hq : ∀ {a a' : Points (reduction k ⋙ H)} (f : a ⟶ a'),
      Φ.map ((coeff.obj W).map f.1) (q a) = q a')
    (c : Φ.obj W) (hdom : ∀ a, IsDomain a.1.1 → q a = Φ.map (unit a.1 W) c)
    (a : Points (reduction k ⋙ H)) : q a = Φ.map (unit a.1 W) c := by
  let F := tensorWith W ⋙ Φ
  let push : ∀ (a : Points (reduction k ⋙ H)) {B : Algebras k}, (a.1 ⟶ B) →
      Points (reduction k ⋙ H) :=
    fun a B f => Functor.elementsMk _ B ((reduction k ⋙ H).map f a.2)
  have hpush : ∀ (a : Points (reduction k ⋙ H)) {B : Algebras k} (f : a.1 ⟶ B),
      Φ.map ((coeff.obj W).map f) (q a) = q (push a f) :=
    fun a B f => hq (⟨f, rfl⟩ : a ⟶ push a f)
  have hunit : ∀ {A B : Algebras k} (f : A ⟶ B),
      Φ.map ((coeff.obj W).map f) (Φ.map (unit A W) c) = Φ.map (unit B W) c := fun f => by
    rw [← ConcreteCategory.comp_apply, ← Φ.map_comp, unit_naturality]
  have hprim : ∀ a : Points (reduction k ⋙ H),
      (⊥ : Ideal a.1.1).IsPrimary → q a = Φ.map (unit a.1 W) c := by
    intro a ha
    have : Algebra.FiniteType k a.1.1 := a.1.2
    obtain ⟨A', B, _, _, _, _, hA', hB, hBd, j, σ, r, hj, hσr, hr⟩ :=
      exists_retraction_onto_domain (k := k) a.1.1 ha
    let A'' : Algebras k := ⟨CommAlgCat.of k A', hA'⟩
    let B' : Algebras k := ⟨CommAlgCat.of k B, hB⟩
    let jh : a.1 ⟶ A'' := ObjectProperty.homMk (CommAlgCat.ofHom j)
    let rh : A'' ⟶ B' := ObjectProperty.homMk (CommAlgCat.ofHom r)
    let σh : B' ⟶ A'' := ObjectProperty.homMk (CommAlgCat.ofHom σ)
    refine map_injective F (f := j.toLinearMap) hj ?_
    change Φ.map ((coeff.obj W).map jh) _ = Φ.map ((coeff.obj W).map jh) _
    rw [hpush, hunit]
    let a' := push a jh
    let b := push a' rh
    let g : b ⟶ a' := ⟨σh, by
      change (reduction k ⋙ H).map σh ((reduction k ⋙ H).map rh a'.2) = a'.2
      rw [map_map_apply, Functor.comp_map, Functor.map_comp, reduction_map_retraction rh σh
        (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext hσr)) hr, Functor.map_id_apply]⟩
    change q a' = _
    rw [← hq g, hdom b hBd]
    exact hunit σh
  have : Algebra.FiniteType k a.1.1 := a.1.2
  have : IsNoetherianRing a.1.1 := Algebra.FiniteType.isNoetherianRing k a.1.1
  obtain ⟨s, hs, hsp⟩ := Submodule.isLasker a.1.1 a.1.1 ⊥
  refine map_eq_of_forall F (ι := {Q // Q ∈ s})
    (f := fun Q => (Ideal.Quotient.mkₐ k (Q.1 : Ideal a.1.1)).toLinearMap) (fun v hv => ?_)
    fun Q => ?_
  · have : v ∈ s.inf id := by
      rw [Submodule.mem_finsetInf]
      exact fun Q hQ => Ideal.Quotient.eq_zero_iff_mem.1 (hv ⟨Q, hQ⟩)
    simpa [hs] using this
  · let AQ : Algebras k := ⟨CommAlgCat.of k (a.1.1 ⧸ (Q.1 : Ideal a.1.1)), inferInstance⟩
    let π : a.1 ⟶ AQ :=
      ObjectProperty.homMk (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (Q.1 : Ideal a.1.1)))
    change Φ.map ((coeff.obj W).map π) _ = Φ.map ((coeff.obj W).map π) _
    rw [hpush, hunit]
    refine hprim (push a π) (Ideal.isPrimary_iff.2 ⟨?_, fun {x y} hxy => ?_⟩)
    · have := Ideal.Quotient.nontrivial_iff.2 (Ideal.isPrimary_iff.1 (hsp Q.2)).1
      exact bot_ne_top
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk _ (x * y) = 0 at hxy
      rcases (Ideal.isPrimary_iff.1 (hsp Q.2)).2 (Ideal.Quotient.eq_zero_iff_mem.1 hxy) with h | h
      · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.2 h)
      · obtain ⟨n, hn⟩ := h
        exact Or.inr ⟨n, (map_pow _ y n).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hn)⟩

end DerivedGeometry.RanContractible
