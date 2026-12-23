/-
Tensor products of quasi-isomorphisms over a field.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# The tensor product of two quasi-isomorphisms

Over a field, tensor products of quasi-isomorphisms between modules with square-zero
endomorphisms are quasi-isomorphisms, for the differential `d ⊗ 1 + ε ⊗ d` with a sign map `ε`.
No grading enters.

* `ChainFactorization.IsHomologyIso.rTensor`, `.lTensor`: tensoring with a free module.
* `ChainFactorization.IsHomologyIso.tensorMap`: the tensor product of two quasi-isomorphisms.
-/

universe w v v₁ v₂ v₃ v₄

open TensorProduct

namespace ChainFactorization

variable {R : Type w} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M] {M' : Type v₂}
  [AddCommGroup M'] [Module R M'] {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'} {f : M →ₗ[R] M'}

/-- Linear equivalences that commute with the endomorphisms carry quasi-isomorphisms to
quasi-isomorphisms. -/
theorem IsHomologyIso.conj {P : Type v₃} [AddCommGroup P] [Module R P] {P' : Type v₄}
    [AddCommGroup P'] [Module R P'] {dP : P →ₗ[R] P} {dP' : P' →ₗ[R] P'} {g : P →ₗ[R] P'}
    (e : P ≃ₗ[R] M) (e' : P' ≃ₗ[R] M') (he : ∀ x, e (dP x) = dM (e x))
    (he' : ∀ x, e' (dP' x) = dM' (e' x)) (hfg : ∀ x, e' (g x) = f (e x))
    (h : IsHomologyIso dM dM' f) : IsHomologyIso dP dP' g := by
  have hs : e'.symm.toLinearMap ∘ₗ dM' = dP' ∘ₗ e'.symm.toLinearMap :=
    LinearMap.ext fun y => e'.injective (by simp [he'])
  have hP : IsHomologyIso dP dM' (f ∘ₗ e.toLinearMap) :=
    (IsHomologyIso.of_bijective (LinearMap.ext he) e.bijective).comp h
  convert hP.comp (IsHomologyIso.of_bijective hs e'.symm.bijective) using 1
  exact LinearMap.ext fun x => e'.injective (by simp [hfg])

/-- Multiplying the endomorphisms by automorphisms that commute with them and with `f` keeps a
quasi-isomorphism: kernels and images stay the same. -/
theorem IsHomologyIso.twist (h : IsHomologyIso dM dM' f) (t : M ≃ₗ[R] M) (u : M' ≃ₗ[R] M')
    (ht : ∀ x, t (dM x) = dM (t x)) (hu : ∀ y, u (dM' y) = dM' (u y))
    (hft : ∀ x, f (t x) = u (f x)) :
    IsHomologyIso (t.toLinearMap ∘ₗ dM) (u.toLinearMap ∘ₗ dM') f := by
  refine ⟨LinearMap.ext fun x => ?_, fun x hx ⟨w, hw⟩ => ?_, fun z hz => ?_⟩
  · simp [hft, show f (dM x) = dM' (f x) from LinearMap.congr_fun h.1 x]
  · obtain ⟨a, ha⟩ := h.2.1 x (t.map_eq_zero_iff.1 hx) ⟨u w, by rw [← hu, ← hw]; rfl⟩
    refine ⟨t.symm a, ?_⟩
    rw [← ha]
    show t (dM (t.symm a)) = dM a
    rw [ht, t.apply_symm_apply]
  · obtain ⟨x, hx, w, hw⟩ := h.2.2 z (u.map_eq_zero_iff.1 hz)
    refine ⟨x, by simp [hx], u.symm w, ?_⟩
    rw [LinearMap.comp_apply, ← hw]
    exact (hu _).trans (congrArg dM' (u.apply_symm_apply w))

/-- Quasi-isomorphisms may be applied to all the values of finitely supported functions. -/
theorem IsHomologyIso.mapRange (h : IsHomologyIso dM dM' f) (ι : Type v₃) :
    IsHomologyIso (Finsupp.mapRange.linearMap (α := ι) dM)
      (Finsupp.mapRange.linearMap (α := ι) dM') (Finsupp.mapRange.linearMap (α := ι) f) := by
  classical
  refine ⟨LinearMap.ext fun x => Finsupp.ext fun i => ?_, fun x hx ⟨w, hw⟩ => ?_,
    fun z hz => ?_⟩
  · simpa using LinearMap.congr_fun h.1 (x i)
  · have hi : ∀ i, ∃ a, dM a = x i := fun i =>
      h.2.1 (x i) (by simpa using DFunLike.congr_fun hx i)
        ⟨w i, by simpa using DFunLike.congr_fun hw i⟩
    choose a ha using hi
    refine ⟨Finsupp.onFinset x.support (fun i => if i ∈ x.support then a i else 0)
      (fun i hi => by_contra fun hn => hi (if_neg hn)), Finsupp.ext fun i => ?_⟩
    by_cases hs : i ∈ x.support <;> simp_all
  · have hi : ∀ i, ∃ b, dM b = 0 ∧ ∃ c, dM' c = z i - f b := fun i =>
      h.2.2 (z i) (by simpa using DFunLike.congr_fun hz i)
    choose b hb c hc using hi
    refine ⟨Finsupp.onFinset z.support (fun i => if i ∈ z.support then b i else 0)
      (fun i hi => by_contra fun hn => hi (if_neg hn)), Finsupp.ext fun i => ?_,
      Finsupp.onFinset z.support (fun i => if i ∈ z.support then c i else 0)
      (fun i hi => by_contra fun hn => hi (if_neg hn)), Finsupp.ext fun i => ?_⟩
    · by_cases hs : i ∈ z.support <;> simp_all
    · by_cases hs : i ∈ z.support <;> simp_all

/-- Tensoring with a free module on the right keeps quasi-isomorphisms. -/
theorem IsHomologyIso.rTensor (h : IsHomologyIso dM dM' f) (V : Type v) [AddCommGroup V]
    [Module R V] [Module.Free R V] :
    IsHomologyIso (dM.rTensor V) (dM'.rTensor V) (f.rTensor V) := by
  classical
  let b := Module.Free.chooseBasis R V
  let e := fun (X : Type _) [AddCommGroup X] [Module R X] =>
    (TensorProduct.congr (LinearEquiv.refl R X) b.repr).trans
      (TensorProduct.finsuppScalarRight R R X (Module.Free.ChooseBasisIndex R V))
  refine (h.mapRange (Module.Free.ChooseBasisIndex R V)).conj (e M)
    ((TensorProduct.congr (LinearEquiv.refl R M') b.repr).trans
      (TensorProduct.finsuppScalarRight R R M' _)) ?_ ?_ ?_ <;>
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m v => refine Finsupp.ext fun i => ?_; simp [e]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Tensoring with a free module on the left keeps quasi-isomorphisms. -/
theorem IsHomologyIso.lTensor (h : IsHomologyIso dM dM' f) (V : Type v) [AddCommGroup V]
    [Module R V] [Module.Free R V] :
    IsHomologyIso (dM.lTensor V) (dM'.lTensor V) (f.lTensor V) := by
  refine (h.rTensor V).conj (TensorProduct.comm R V M) (TensorProduct.comm R V M') ?_ ?_ ?_ <;>
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m v => simp
    | add x y hx hy => simp only [map_add, hx, hy]

section Field

variable {K : Type w} [Field K] {A : Type v₁} [AddCommGroup A] [Module K A] {A' : Type v₂}
  [AddCommGroup A'] [Module K A'] {B : Type v₃} [AddCommGroup B] [Module K B] {B' : Type v₄}
  [AddCommGroup B'] [Module K B'] {dA : A →ₗ[K] A} {dA' : A' →ₗ[K] A'} {dB : B →ₗ[K] B}
  {dB' : B' →ₗ[K] B'} {εA : A →ₗ[K] A} {εA' : A' →ₗ[K] A'} {f : A →ₗ[K] A'} {g : B →ₗ[K] B'}

/-- The differential `d ⊗ 1 + ε ⊗ d` squares to zero when `ε` anticommutes with `d`. -/
theorem twistedTensorD_sq (hA : dA ∘ₗ dA = 0) (hB : dB ∘ₗ dB = 0)
    (hanti : dA ∘ₗ εA + εA ∘ₗ dA = 0) :
    (map dA LinearMap.id + map εA dB) ∘ₗ (map dA LinearMap.id + map εA dB) = 0 := by
  refine TensorProduct.ext' fun a b => ?_
  have ha : dA (dA a) = 0 := LinearMap.congr_fun hA a
  have hb : dB (dB b) = 0 := LinearMap.congr_fun hB b
  have hab : dA (εA a) = -εA (dA a) := eq_neg_of_add_eq_zero_left (LinearMap.congr_fun hanti a)
  simp [ha, hb, hab, TensorProduct.neg_tmul]

/-- Tensoring a quasi-isomorphism with the identity of a complex, the second factor, gives a
quasi-isomorphism for `d ⊗ 1 + ε ⊗ d`. -/
theorem IsHomologyIso.tensorMap_id (hA : dA ∘ₗ dA = 0) (hA' : dA' ∘ₗ dA' = 0)
    (hB : dB ∘ₗ dB = 0) (hanti : dA ∘ₗ εA + εA ∘ₗ dA = 0)
    (hanti' : dA' ∘ₗ εA' + εA' ∘ₗ dA' = 0) (hfε : f ∘ₗ εA = εA' ∘ₗ f)
    (h : IsHomologyIso dA dA' f) :
    IsHomologyIso (map dA LinearMap.id + map εA dB) (map dA' LinearMap.id + map εA' dB)
      (map f (LinearMap.id : B →ₗ[K] B)) := by
  let Z := LinearMap.ker dB
  refine IsHomologyIso.of_exact (i := Z.subtype.lTensor A) (i' := Z.subtype.lTensor A')
    (π := dB.rangeRestrict.lTensor A) (π' := dB.rangeRestrict.lTensor A')
    (fA := f.rTensor Z) (fP := f.rTensor (LinearMap.range dB))
    (dA := dA.rTensor Z) (dA' := dA'.rTensor Z)
    (dP := dA.rTensor (LinearMap.range dB)) (dP' := dA'.rTensor (LinearMap.range dB))
    (twistedTensorD_sq hA hB hanti) (twistedTensorD_sq hA' hB hanti') ?_
    (Module.Flat.lTensor_preserves_injective_linearMap _ Z.injective_subtype)
    (Module.Flat.lTensor_preserves_injective_linearMap _ Z.injective_subtype)
    (lTensor_exact A ?_ dB.surjective_rangeRestrict)
    (lTensor_exact A' ?_ dB.surjective_rangeRestrict)
    (LinearMap.lTensor_surjective A dB.surjective_rangeRestrict)
    (LinearMap.lTensor_surjective A' dB.surjective_rangeRestrict) ?_ ?_ ?_ ?_ ?_ ?_
    (h.rTensor Z) (h.rTensor (LinearMap.range dB))
  · refine TensorProduct.ext' fun a b => ?_
    simp [show f (dA a) = dA' (f a) from LinearMap.congr_fun h.1 a,
      show f (εA a) = εA' (f a) from LinearMap.congr_fun hfε a]
  · rw [LinearMap.exact_iff]; simp [Z]
  · rw [LinearMap.exact_iff]; simp [Z]
  · exact TensorProduct.ext' fun a b => by simp [show dB (b : B) = 0 from b.2]
  · exact TensorProduct.ext' fun a b => by simp [show dB (b : B) = 0 from b.2]
  · exact TensorProduct.ext' fun a b => by
      simp [show dB.rangeRestrict (dB b) = 0 from Subtype.ext (LinearMap.congr_fun hB b)]
  · exact TensorProduct.ext' fun a b => by
      simp [show dB.rangeRestrict (dB b) = 0 from Subtype.ext (LinearMap.congr_fun hB b)]
  · exact TensorProduct.ext' fun a b => by simp
  · exact TensorProduct.ext' fun a b => by simp

/-- Tensoring a quasi-isomorphism with the identity of a complex, the first factor, gives a
quasi-isomorphism for `d ⊗ 1 + ε ⊗ d`. -/
theorem IsHomologyIso.id_tensorMap (hA : dA ∘ₗ dA = 0) (hB : dB ∘ₗ dB = 0)
    (hB' : dB' ∘ₗ dB' = 0) (hanti : dA ∘ₗ εA + εA ∘ₗ dA = 0) (hinv : εA ∘ₗ εA = LinearMap.id)
    (h : IsHomologyIso dB dB' g) :
    IsHomologyIso (map dA LinearMap.id + map εA dB) (map dA LinearMap.id + map εA dB')
      (map (LinearMap.id : A →ₗ[K] A) g) := by
  have hab : ∀ a, dA (εA a) = -εA (dA a) := fun a =>
    eq_neg_of_add_eq_zero_left (LinearMap.congr_fun hanti a)
  have hee : ∀ a, εA (εA a) = a := fun a => LinearMap.congr_fun hinv a
  let Z := LinearMap.ker dA
  let εZ : Z ≃ₗ[K] Z := LinearEquiv.ofInvolutive
    (εA.restrict fun a (ha : a ∈ Z) => show dA (εA a) = 0 by
      rw [hab, show dA a = 0 from ha, map_zero, neg_zero])
    fun a => Subtype.ext (hee a)
  have hR : ∀ a ∈ LinearMap.range dA, εA a ∈ LinearMap.range dA := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-εA a, by rw [map_neg, hab, neg_neg]⟩
  have hεZ : ∀ a, (εZ a : A) = εA a := fun _ => rfl
  let εR : LinearMap.range dA ≃ₗ[K] LinearMap.range dA :=
    LinearEquiv.ofInvolutive ((εA.restrict hR)) fun a => Subtype.ext (hee a)
  have hsub : ∀ (V : Submodule K A) (e : V ≃ₗ[K] V) (s : K), s * s = 1 →
      (∀ v, e (e v) = v) → IsHomologyIso (map (s • e.toLinearMap) dB) (map (s • e.toLinearMap) dB')
        (g.lTensor V) := by
    intro V e s hs he
    let t : V ≃ₗ[K] V := LinearEquiv.ofInvolutive (s • e.toLinearMap) fun v => by
      simp [smul_smul, hs, he]
    have htv : ∀ v, t v = s • e v := fun _ => rfl
    have key := (h.lTensor V).twist (TensorProduct.congr t (LinearEquiv.refl K B))
      (TensorProduct.congr t (LinearEquiv.refl K B'))
    convert key ?_ ?_ ?_ using 1
    · exact TensorProduct.ext' fun v b => by simp [htv]
    · exact TensorProduct.ext' fun v b => by simp [htv]
    all_goals
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul v b => simp [htv]
      | add x y hx hy => simp only [map_add, hx, hy]
  refine IsHomologyIso.of_exact (i := Z.subtype.rTensor B) (i' := Z.subtype.rTensor B')
    (π := dA.rangeRestrict.rTensor B) (π' := dA.rangeRestrict.rTensor B')
    (fA := g.lTensor Z) (fP := g.lTensor (LinearMap.range dA))
    (dA := map ((1 : K) • εZ.toLinearMap) dB) (dA' := map ((1 : K) • εZ.toLinearMap) dB')
    (dP := map ((-1 : K) • εR.toLinearMap) dB) (dP' := map ((-1 : K) • εR.toLinearMap) dB')
    (twistedTensorD_sq hA hB hanti) (twistedTensorD_sq hA hB' hanti) ?_
    (Module.Flat.rTensor_preserves_injective_linearMap _ Z.injective_subtype)
    (Module.Flat.rTensor_preserves_injective_linearMap _ Z.injective_subtype)
    (rTensor_exact B ?_ dA.surjective_rangeRestrict)
    (rTensor_exact B' ?_ dA.surjective_rangeRestrict)
    (LinearMap.rTensor_surjective B dA.surjective_rangeRestrict)
    (LinearMap.rTensor_surjective B' dA.surjective_rangeRestrict) ?_ ?_ ?_ ?_ ?_ ?_
    (hsub Z εZ 1 (one_mul 1) fun v => Subtype.ext (hee v))
    (hsub _ εR (-1) (by simp) fun v => Subtype.ext (hee v))
  · exact TensorProduct.ext' fun a b => by
      simp [show g (dB b) = dB' (g b) from LinearMap.congr_fun h.1 b]
  · rw [LinearMap.exact_iff]; simp [Z]
  · rw [LinearMap.exact_iff]; simp [Z]
  · exact TensorProduct.ext' fun a b => by simp [hεZ, show dA (a : A) = 0 from a.2]
  · exact TensorProduct.ext' fun a b => by simp [hεZ, show dA (a : A) = 0 from a.2]
  · exact TensorProduct.ext' fun a b => by
      simp [show dA.rangeRestrict (dA a) = 0 from Subtype.ext (LinearMap.congr_fun hA a),
        show dA.rangeRestrict (εA a) = -εR (dA.rangeRestrict a) from Subtype.ext (hab a)]
  · exact TensorProduct.ext' fun a b => by
      simp [show dA.rangeRestrict (dA a) = 0 from Subtype.ext (LinearMap.congr_fun hA a),
        show dA.rangeRestrict (εA a) = -εR (dA.rangeRestrict a) from Subtype.ext (hab a)]
  · exact TensorProduct.ext' fun a b => by simp
  · exact TensorProduct.ext' fun a b => by simp

/-- **Künneth.** Over a field the tensor product of two quasi-isomorphisms is one. -/
theorem IsHomologyIso.tensorMap (hA : dA ∘ₗ dA = 0) (hA' : dA' ∘ₗ dA' = 0) (hB : dB ∘ₗ dB = 0)
    (hB' : dB' ∘ₗ dB' = 0) (hanti : dA ∘ₗ εA + εA ∘ₗ dA = 0)
    (hanti' : dA' ∘ₗ εA' + εA' ∘ₗ dA' = 0) (hinv : εA' ∘ₗ εA' = LinearMap.id)
    (hfε : f ∘ₗ εA = εA' ∘ₗ f) (hf : IsHomologyIso dA dA' f) (hg : IsHomologyIso dB dB' g) :
    IsHomologyIso (map dA LinearMap.id + map εA dB) (map dA' LinearMap.id + map εA' dB')
      (map f g) := by
  convert (hf.tensorMap_id hA hA' hB hanti hanti' hfε).comp
    (hg.id_tensorMap hA' hB hB' hanti' hinv) using 1
  exact TensorProduct.ext' fun a b => rfl

end Field

end ChainFactorization
