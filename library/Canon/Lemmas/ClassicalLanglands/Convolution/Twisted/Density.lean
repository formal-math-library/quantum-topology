import Canon.ClassicalLanglands.ClosedSubfunctor
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# A closed condition holds along a factor on a closed subfunctor

Over a field every algebra is free as a module.  Hence, for a closed subfunctor `W` of a product
`F × G` and any subfunctor `B` of `G`, the points `x` of `F` with `(x, y) ∈ W` for all points `y`
of `B` over all further algebras form a closed subfunctor of `F`.  So reduced closures of sets of
rational points commute with products.

## Main results

* `AlgebraicGeometry.exists_isClosedSubfunctor_forall`: the closed subfunctor.
* `AlgebraicGeometry.mem_of_forall_ground`: a closed condition on pairs of rational points of two
  sets holds on their reduced closures.
-/

noncomputable section

universe u v w

open CategoryTheory TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- An element of a tensor product vanishes under a map of the first factor once the map kills
all its coefficients. -/
theorem map_eq_zero_of_coefficients {M N P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [AddCommGroup P] [Module k P] (f : M →ₗ[k] P) (j : M ⊗[k] N)
    (h : ∀ l : N →ₗ[k] k, f (TensorProduct.rid k M (l.lTensor M j)) = 0) : f.rTensor N j = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k N
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b j
  have hc : ∀ i, f (c i) = 0 := fun i => by
    have := h (b.coord i)
    rw [map_finsuppSum, map_finsuppSum, map_finsuppSum, Finsupp.sum_eq_single i
      (fun a _ ha => by simp [Finsupp.single_eq_of_ne ha.symm]) (fun _ => by simp)] at this
    simpa using this
  rw [map_finsuppSum]
  exact Finset.sum_eq_zero fun i _ => by simp [hc i]

variable {F : CommAlgCat.{u} k ⥤ Type w} {G : CommAlgCat.{u} k ⥤ Type w}

/-- The points `x` of `F` such that `(x, y)` lies in a closed subfunctor `W` of `F × G` for every
point `y` of `B` over every further algebra form a closed subfunctor. -/
theorem exists_isClosedSubfunctor_forall {W : Subfunctor (FunctorToTypes.prod F G)}
    (hW : IsClosedSubfunctor W) (B : Subfunctor G) :
    ∃ D : Subfunctor F, IsClosedSubfunctor D ∧ ∀ (R : CommAlgCat.{u} k) (x : F.obj R),
      x ∈ D.obj R ↔ ∀ (T : CommAlgCat.{u} k) (ψ : R ⟶ T), ∀ y ∈ B.obj T,
        (F.map ψ x, y) ∈ W.obj T := by
  refine ⟨{
      obj := fun R => {x | ∀ (T : CommAlgCat.{u} k) (ψ : R ⟶ T), ∀ y ∈ B.obj T,
        (F.map ψ x, y) ∈ W.obj T}
      map := fun {R S} φ x hx T ψ y hy => by
        have := hx T (φ ≫ ψ) y hy
        rwa [Functor.map_comp_apply] at this },
    fun R x => ?_, fun R x => Iff.rfl⟩
  let ι₁ := fun T : CommAlgCat.{u} k => CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : R →ₐ[k] (R : Type u) ⊗[k] (T : Type u))
  let ι₂ := fun T : CommAlgCat.{u} k => CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight : T →ₐ[k] (R : Type u) ⊗[k] (T : Type u))
  choose J hJ using fun (T : CommAlgCat.{u} k) (y : G.obj T) =>
    hW (CommAlgCat.of k ((R : Type u) ⊗[k] (T : Type u))) (F.map (ι₁ T) x, G.map (ι₂ T) y)
  let I : Ideal R := Ideal.span {a | ∃ (T : CommAlgCat.{u} k), ∃ y ∈ B.obj T, ∃ j ∈ J T y,
    ∃ l : T →ₗ[k] k, a = TensorProduct.rid k R (l.lTensor R j)}
  refine ⟨I, fun U ψ => ⟨fun h a ha => ?_, fun h T χ y hy => ?_⟩⟩
  · refine (Ideal.span_le (I := RingHom.ker ψ.hom.toRingHom)).2 ?_ ha
    rintro _ ⟨T, y, hy, j, hj, l, rfl⟩
    let T' := CommAlgCat.of k ((U : Type u) ⊗[k] (T : Type u))
    let χ : U ⟶ T' := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
    let e : T ⟶ T' := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
    let m : CommAlgCat.of k ((R : Type u) ⊗[k] (T : Type u)) ⟶ T' :=
      CommAlgCat.ofHom (Algebra.TensorProduct.map ψ.hom (AlgHom.id k T))
    have h₁ : ι₁ T ≫ m = ψ ≫ χ := by
      ext r
      exact (Algebra.TensorProduct.map_tmul _ _ r 1).trans (congrArg _ (map_one _))
    have h₂ : ι₂ T ≫ m = e := by
      ext t
      exact (Algebra.TensorProduct.map_tmul _ _ 1 t).trans
        (congrArg (· ⊗ₜ[k] t) (map_one ψ.hom))
    have hmem := h T' χ (G.map e y) (B.map e hy)
    rw [← Functor.map_comp_apply, ← h₁, ← h₂, Functor.map_comp_apply,
      Functor.map_comp_apply] at hmem
    have hj0 : ψ.hom.toLinearMap.rTensor T j = 0 := (hJ T y _ m).1 hmem j hj
    have hcomm : ψ.hom.toLinearMap ∘ₗ (TensorProduct.rid k R).toLinearMap ∘ₗ l.lTensor R =
        (TensorProduct.rid k U).toLinearMap ∘ₗ l.lTensor U ∘ₗ
          ψ.hom.toLinearMap.rTensor T := by
      ext r t
      simp
    exact (LinearMap.congr_fun hcomm j).trans
      (by rw [LinearMap.comp_apply, LinearMap.comp_apply, hj0, map_zero, map_zero])
  · let f : R ⟶ T := ψ ≫ χ
    let m : CommAlgCat.of k ((R : Type u) ⊗[k] (T : Type u)) ⟶ T :=
      CommAlgCat.ofHom (Algebra.TensorProduct.lift f.hom (AlgHom.id k T) fun _ _ => Commute.all _ _)
    have h₁ : ι₁ T ≫ m = ψ ≫ χ := by
      ext r
      exact (Algebra.TensorProduct.lift_tmul f.hom (AlgHom.id k T) (fun _ _ => Commute.all _ _)
        r 1).trans (mul_one _)
    have h₂ : ι₂ T ≫ m = 𝟙 T := by
      ext t
      exact (Algebra.TensorProduct.lift_tmul f.hom (AlgHom.id k T) (fun _ _ => Commute.all _ _)
        1 t).trans ((congrArg (· * t) (map_one f.hom)).trans (one_mul t))
    have key : ((F.map m (F.map (ι₁ T) x), G.map m (G.map (ι₂ T) y)) :
        F.obj T × G.obj T) ∈ W.obj T := (hJ T y T m).2 fun j hj => by
      have h0 : f.hom.toLinearMap.rTensor T j = 0 := map_eq_zero_of_coefficients _ j fun l =>
        (congrArg χ (h _ (Ideal.subset_span ⟨T, y, hy, j, hj, l, rfl⟩))).trans (map_zero χ.hom)
      have hm : m.hom.toLinearMap = LinearMap.mul' k T ∘ₗ f.hom.toLinearMap.rTensor T := by
        ext r t
        exact Algebra.TensorProduct.lift_tmul f.hom (AlgHom.id k T) (fun _ _ => Commute.all _ _) r t
      exact (LinearMap.congr_fun hm j).trans (by simp [h0])
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, h₁, h₂, Functor.map_comp_apply,
      show G.map (𝟙 T) y = y from by rw [CategoryTheory.Functor.map_id]; rfl] at key
    exact key

/-- A closed condition on pairs that holds on the rational pairs of `s` and `t` holds on all
points of their reduced closures. -/
theorem mem_of_forall_ground {W : Subfunctor (FunctorToTypes.prod F G)}
    (hW : IsClosedSubfunctor W) {s : Set (F.obj (CommAlgCat.of k k))}
    {t : Set (G.obj (CommAlgCat.of k k))}
    (h : ∀ x ∈ s, ∀ y ∈ t, (x, y) ∈ W.obj (CommAlgCat.of k k))
    {R : CommAlgCat.{u} k} {x : F.obj R} (hx : x ∈ (pointsClosure F s).obj R)
    {y : G.obj R} (hy : y ∈ (pointsClosure G t).obj R) : (x, y) ∈ W.obj R := by
  obtain ⟨D, hD, hD'⟩ := exists_isClosedSubfunctor_forall hW (pointsClosure G t)
  have hs : s ⊆ D.obj (CommAlgCat.of k k) := fun a ha => (hD' _ a).2 fun T ψ b hb => by
    -- the points `b` with `(a, b) ∈ W` form a closed subfunctor containing `t`
    let c : ∀ S : CommAlgCat.{u} k, F.obj S := fun S =>
      F.map (CommAlgCat.ofHom (Algebra.ofId k S)) a
    have hc : ∀ {S S' : CommAlgCat.{u} k} (φ : S ⟶ S'), F.map φ (c S) = c S' := fun φ => by
      rw [← Functor.map_comp_apply]
      exact congrArg (fun e => F.map e a) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
    have hψ : c T = F.map ψ a :=
      congrArg (fun e => F.map e a) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
    let V : Subfunctor G :=
      { obj := fun S => {z | (c S, z) ∈ W.obj S}
        map := fun {S S'} φ z hz => by
          have : (F.map φ (c S), G.map φ z) ∈ W.obj S' := W.map φ hz
          rwa [hc φ] at this }
    have hV : IsClosedSubfunctor V := fun S z => by
      obtain ⟨I, hI⟩ := hW S (c S, z)
      refine ⟨I, fun S' φ => ?_⟩
      rw [← hI S' φ]
      show (c S', G.map φ z) ∈ W.obj S' ↔ (F.map φ (c S), G.map φ z) ∈ W.obj S'
      rw [hc φ]
    have htV : t ⊆ V.obj (CommAlgCat.of k k) := fun z hz => by
      show (c (CommAlgCat.of k k), z) ∈ W.obj _
      have : c (CommAlgCat.of k k) = a := by
        show F.map _ a = a
        rw [show (CommAlgCat.ofHom (Algebra.ofId k k) :
          CommAlgCat.of k k ⟶ CommAlgCat.of k k) = 𝟙 _ from
          CommAlgCat.hom_ext (Subsingleton.elim _ _), CategoryTheory.Functor.map_id]
        rfl
      rw [this]
      exact h a ha z hz
    rw [← hψ]
    exact mem_pointsClosure.1 hb V hV htV
  simpa using (hD' R x).1 (pointsClosure_le hD hs R hx) R (𝟙 R) y hy

end AlgebraicGeometry
