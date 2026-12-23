import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Cover

/-!
# Closedness of a subfunctor is fppf local

A closed subfunctor contains a point as soon as it contains it fppf locally, and conversely a
subfunctor with this property that is closed fppf locally on every point is closed.
-/

noncomputable section

universe u w

open CategoryTheory Opposite TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type w}

/-- A closed subfunctor contains a point that it contains fppf locally. -/
theorem IsClosedSubfunctor.mem_of_locally {Z : Subfunctor F} (hZ : IsClosedSubfunctor Z)
    {R : CommAlgCat.{u} k} {x : F.obj R} {S : Sieve (op R)}
    (hS : S ∈ affineFppfTopology (CommRingCat.of k) (op R))
    (h : ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → F.map φ x ∈ Z.obj T) :
    x ∈ Z.obj R := by
  obtain ⟨I, hI⟩ := hZ R x
  obtain ⟨ι, hι, Y, φ, hφS, hflat, hsurj⟩ := exists_finite_flat_family_of_mem hS
  let : ∀ i, Algebra R (Y i) := fun i => (φ i).hom.toRingHom.toAlgebra
  have : ∀ i, Module.Flat R (Y i) := fun i => RingHom.flat_algebraMap_iff.1 (hflat i)
  have hI0 : ∀ a ∈ I, a = 0 := fun a ha => by
    refine eq_zero_of_forall_tmul_eq_zero (R := R) (T := R) (fun i => (Y i : Type u)) hsurj a
      fun i => ?_
    apply (TensorProduct.lid (R : Type u) (Y i : Type u)).injective
    rw [TensorProduct.lid_tmul, map_zero, ← Algebra.algebraMap_eq_smul_one]
    exact (hI _ (φ i)).1 (h _ (φ i) (hφS i)) a ha
  simpa using (hI R (𝟙 R)).2 fun a ha => by simp [hI0 a ha]

/-- A subfunctor that contains the points that it contains fppf locally and is closed fppf
locally on every point is closed. -/
theorem isClosedSubfunctor_of_locally {Z : Subfunctor F}
    (hloc : ∀ (R : CommAlgCat.{u} k) (x : F.obj R) (S : Sieve (op R)),
      S ∈ affineFppfTopology (CommRingCat.of k) (op R) →
      (∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → F.map φ x ∈ Z.obj T) → x ∈ Z.obj R)
    (hcov : ∀ (R : CommAlgCat.{u} k) (x : F.obj R), ∃ S : Sieve (op R),
      S ∈ affineFppfTopology (CommRingCat.of k) (op R) ∧
      ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → ∃ I : Ideal T,
        ∀ (U : CommAlgCat.{u} k) (ψ : T ⟶ U),
          F.map ψ (F.map φ x) ∈ Z.obj U ↔ ∀ a ∈ I, ψ a = 0) :
    IsClosedSubfunctor Z := by
  intro R x
  obtain ⟨S, hS, hideal⟩ := hcov R x
  obtain ⟨ι, hι, Y, φ, hφS, hflat, hsurj⟩ := exists_finite_flat_family_of_mem hS
  choose J hJ using fun i => hideal (Y i) (φ i) (hφS i)
  let : ∀ i, Algebra R (Y i) := fun i => (φ i).hom.toRingHom.toAlgebra
  have : ∀ i, IsScalarTower k R (Y i) := fun i =>
    IsScalarTower.of_algebraMap_eq fun c => ((φ i).hom.commutes c).symm
  have : ∀ i, Module.Flat R (Y i) := fun i => RingHom.flat_algebraMap_iff.1 (hflat i)
  -- the two ideals that cut out `x` on an overlap agree
  have compat : ∀ i j, (J j).map
      (Algebra.TensorProduct.includeLeftRingHom : Y j →+* (Y j : Type u) ⊗[R] (Y i : Type u)) ≤
      (J i).map (Algebra.TensorProduct.includeRight :
        (Y i : Type u) →ₐ[R] (Y j : Type u) ⊗[R] (Y i : Type u)).toRingHom := by
    intro i j
    refine Ideal.map_le_iff_le_comap.2 fun b hb => ?_
    set K := (J i).map (Algebra.TensorProduct.includeRight :
      (Y i : Type u) →ₐ[R] (Y j : Type u) ⊗[R] (Y i : Type u)).toRingHom
    let π := Ideal.Quotient.mkₐ k K
    let f : Y j ⟶ CommAlgCat.of k (((Y j : Type u) ⊗[R] (Y i : Type u)) ⧸ K) :=
      CommAlgCat.ofHom (π.comp ((Algebra.TensorProduct.includeLeft :
        (Y j : Type u) →ₐ[R] (Y j : Type u) ⊗[R] (Y i : Type u)).restrictScalars k))
    let g : Y i ⟶ CommAlgCat.of k (((Y j : Type u) ⊗[R] (Y i : Type u)) ⧸ K) :=
      CommAlgCat.ofHom (π.comp ((Algebra.TensorProduct.includeRight :
        (Y i : Type u) →ₐ[R] (Y j : Type u) ⊗[R] (Y i : Type u)).restrictScalars k))
    have hfg : φ j ≫ f = φ i ≫ g := by
      ext r
      exact congrArg π (((Algebra.TensorProduct.includeLeft :
          (Y j : Type u) →ₐ[R] (Y j : Type u) ⊗[R] (Y i : Type u)).commutes r).trans
        ((Algebra.TensorProduct.includeRight :
          (Y i : Type u) →ₐ[R] (Y j : Type u) ⊗[R] (Y i : Type u)).commutes r).symm)
    have hg : F.map g (F.map (φ i) x) ∈ Z.obj _ := (hJ i _ g).2 fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
    rw [← Functor.map_comp_apply, ← hfg, Functor.map_comp_apply] at hg
    exact Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 ((hJ j _ f).1 hg b hb :))
  obtain ⟨I, hI⟩ := exists_ideal_descent (R := R) (fun i => (Y i : Type u)) J compat
  refine ⟨I, fun T ψ => ?_⟩
  let : Algebra R T := ψ.hom.toRingHom.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun c => (ψ.hom.commutes c).symm
  constructor
  · intro hx a ha
    refine eq_zero_of_forall_tmul_eq_zero (R := R) (T := T) (fun i => (Y i : Type u)) hsurj _
      fun i => ?_
    let p : T ⟶ CommAlgCat.of k ((T : Type u) ⊗[R] (Y i : Type u)) :=
      CommAlgCat.ofHom ((Algebra.TensorProduct.includeLeft :
        (T : Type u) →ₐ[R] (T : Type u) ⊗[R] (Y i : Type u)).restrictScalars k)
    let g : Y i ⟶ CommAlgCat.of k ((T : Type u) ⊗[R] (Y i : Type u)) :=
      CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight :
        (Y i : Type u) →ₐ[R] (T : Type u) ⊗[R] (Y i : Type u)).restrictScalars k)
    have hpg : ψ ≫ p = φ i ≫ g := by
      ext r
      exact ((Algebra.TensorProduct.includeLeft :
          (T : Type u) →ₐ[R] (T : Type u) ⊗[R] (Y i : Type u)).commutes r).trans
        ((Algebra.TensorProduct.includeRight :
          (Y i : Type u) →ₐ[R] (T : Type u) ⊗[R] (Y i : Type u)).commutes r).symm
    have hp := Z.map p hx
    rw [Set.mem_preimage, ← Functor.map_comp_apply, hpg, Functor.map_comp_apply] at hp
    have : g (φ i a) = 0 := (hJ i _ g).1 hp _ (hI i ▸ Ideal.mem_map_of_mem _ ha)
    exact (congrArg (fun f => f.hom a) hpg).trans this
  · intro hI0
    refine hloc T _ (S.pullback ψ.op)
      ((affineFppfTopology (CommRingCat.of k)).pullback_stable _ hS) fun T' χ hχ => ?_
    obtain ⟨J', hJ'⟩ := hideal T' (ψ ≫ χ) hχ
    rw [← Functor.map_comp_apply]
    suffices ∀ a ∈ J', a = 0 by
      simpa using (hJ' T' (𝟙 T')).2 fun a ha => by simp [this a ha]
    intro a ha
    let : Algebra R T' := (ψ ≫ χ).hom.toRingHom.toAlgebra
    have : IsScalarTower k R T' :=
      IsScalarTower.of_algebraMap_eq fun c => ((ψ ≫ χ).hom.commutes c).symm
    refine eq_zero_of_forall_tmul_eq_zero (R := R) (T := T') (fun i => (Y i : Type u)) hsurj _
      fun i => ?_
    let p : T' ⟶ CommAlgCat.of k ((T' : Type u) ⊗[R] (Y i : Type u)) :=
      CommAlgCat.ofHom ((Algebra.TensorProduct.includeLeft :
        (T' : Type u) →ₐ[R] (T' : Type u) ⊗[R] (Y i : Type u)).restrictScalars k)
    let g : Y i ⟶ CommAlgCat.of k ((T' : Type u) ⊗[R] (Y i : Type u)) :=
      CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight :
        (Y i : Type u) →ₐ[R] (T' : Type u) ⊗[R] (Y i : Type u)).restrictScalars k)
    have hpg : (ψ ≫ χ) ≫ p = φ i ≫ g := by
      ext r
      exact ((Algebra.TensorProduct.includeLeft :
          (T' : Type u) →ₐ[R] (T' : Type u) ⊗[R] (Y i : Type u)).commutes r).trans
        ((Algebra.TensorProduct.includeRight :
          (Y i : Type u) →ₐ[R] (T' : Type u) ⊗[R] (Y i : Type u)).commutes r).symm
    have hg : F.map g (F.map (φ i) x) ∈ Z.obj _ := (hJ i _ g).2 fun b hb => by
      have : J i ≤ RingHom.ker g.hom.toRingHom := by
        rw [← hI i, Ideal.map_le_iff_le_comap]
        intro r hr
        change g (φ i r) = 0
        rw [show g (φ i r) = p (χ (ψ r)) from (congrArg (fun f => f.hom r) hpg).symm, hI0 r hr,
          map_zero, map_zero]
      exact this hb
    rw [← Functor.map_comp_apply, ← hpg, Functor.map_comp_apply] at hg
    exact (hJ' _ p).1 hg a ha

end AlgebraicGeometry
