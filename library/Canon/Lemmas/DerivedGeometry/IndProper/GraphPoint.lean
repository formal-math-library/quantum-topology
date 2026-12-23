import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.AnimatedDG.SemifreeHom
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.IndProper.GraphAlgebra

/-!
# The graph at a point with values in a field

Let `a` be cycles of degree zero of a semifree algebra `R` and `c` a point of affine space in a
field `L`.  If `c` misses the closed set cut out by the relations among the `a` modulo
boundaries up to powers, then `1` bounds in the graph.  In any case the graph has a semifree
cover through which the map from `R` and the maps to `L` of semifree algebras lift.

## Main results

* `DerivedGeometry.graphAlgebra.exists_d_eq_one`;
* `DerivedGeometry.graphAlgebra.exists_semifree_cover`.
-/

universe u

open CategoryTheory

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- The tensor product of two connective algebras is connective. -/
theorem tensor_eq_zero_of_neg {A B : CommDGAlgCat.{u} k}
    (hA : ∀ m : ℤ, m < 0 → ∀ x ∈ A.obj.deg m, x = 0)
    (hB : ∀ m : ℤ, m < 0 → ∀ x ∈ B.obj.deg m, x = 0)
    (m : ℤ) (hm : m < 0) (x : (tensor A B).obj.carrier) (hx : x ∈ (tensor A B).obj.deg m) :
    x = 0 := by
  change x ∈ tensorDeg A B m at hx
  induction hx using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => subst hx hy; exact add_zero (0 : TensorCarrier A B)
  | smul c x _ hx => subst hx; exact smul_zero c
  | mem x hx =>
    obtain ⟨i, j, a, b, h, ha, hb, rfl⟩ := hx
    rcases (by omega : i < 0 ∨ j < 0) with h' | h'
    · rw [hA i h' a ha, tm, GradedTensorProduct.tmul, TensorProduct.zero_tmul, map_zero]; rfl
    · rw [hB j h' b hb, tm, GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero]; rfl

/-- The map to the cycles of degree zero of a map out of an algebra in degree zero. -/
def cyclesOfHom {C : Type u} [CommRing C] [Algebra k C] {T : CommDGAlgCat.{u} k}
    (f : ofAlgebra k C ⟶ T) : C →ₐ[k] zeroCycles T :=
  (f.hom.toAlgHom : C →ₐ[k] T.obj.carrier).codRestrict (zeroCycles T) (mem_zeroCycles_of_hom f)

/-- A cycle of degree zero bounds when its image under an acyclic surjection does. -/
theorem exists_d_eq_of_acyclicSurjection {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (hs : ∀ m, ∀ b ∈ B.obj.deg m, ∃ a ∈ A.obj.deg m, f.hom.toAlgHom a = b)
    (hk : ∀ m, ∀ p ∈ A.obj.deg m, f.hom.toAlgHom p = 0 → A.obj.d p = 0 →
      ∃ w ∈ A.obj.deg (m + 1), f.hom.toAlgHom w = 0 ∧ A.obj.d w = p)
    {x : A.obj.carrier} (hx : x ∈ A.obj.deg 0) (hdx : A.obj.d x = 0) {t : B.obj.carrier}
    (ht : t ∈ B.obj.deg 1) (hdt : B.obj.d t = f.hom.toAlgHom x) :
    ∃ b ∈ A.obj.deg 1, A.obj.d b = x := by
  obtain ⟨s, hs', rfl⟩ := hs 1 t ht
  have hd : A.obj.d s ∈ A.obj.deg 0 := by simpa using A.obj.d_mem hs'
  obtain ⟨w, hw, -, hdw⟩ := hk 0 (x - A.obj.d s) (sub_mem hx hd)
    (by rw [map_sub, f.hom.map_d, hdt, sub_self]) (by rw [map_sub, hdx, A.obj.d_d, sub_zero])
  exact ⟨s + w, add_mem hs' (by simpa using hw), by rw [map_add, hdw, add_sub_cancel]⟩

end CommDGAlgCat

namespace DerivedGeometry.graphAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : CommDGAlgCat.{u} k) {σ : Type u}
  (a : σ → CommDGAlgCat.zeroCycles R)

section

variable {C : Type u} [CommRing C] [Algebra k C] (c : σ → C)

/-- The graph of a connective algebra is connective. -/
theorem eq_zero_of_neg (hR : ∀ m : ℤ, m < 0 → ∀ x ∈ R.obj.deg m, x = 0) (m : ℤ) (hm : m < 0)
    (x : (graphAlgebra R a C c).obj.carrier) (hx : x ∈ (graphAlgebra R a C c).obj.deg m) : x = 0 :=
  CellExtension.eq_zero_of_neg (graphCells R a C c)
    (CommDGAlgCat.tensor_eq_zero_of_neg hR fun _ hi _ hy =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne hy) m hm x hx

/-- In the graph a polynomial in `c` and the same polynomial in `a` differ by a boundary. -/
theorem exists_d_eq_eval (f : MvPolynomial σ k) :
    ∃ e ∈ (graphAlgebra R a C c).obj.deg 1, (graphAlgebra R a C c).obj.d e =
      (fromCoeff R a C c).hom.toAlgHom (MvPolynomial.aeval c f) -
        (fromBase R a C c).hom.toAlgHom (MvPolynomial.aeval a f).1 := by
  let T := graphAlgebra R a C c
  let u := (CommDGAlgCat.cyclesOfHom (fromCoeff R a C c)).comp (MvPolynomial.aeval c)
  let v := (CommDGAlgCat.zeroCyclesMap (fromBase R a C c)).comp (MvPolynomial.aeval a)
  have h : (Ideal.Quotient.mkₐ k (CommDGAlgCat.zeroBoundaries T)).comp u =
      (Ideal.Quotient.mkₐ k (CommDGAlgCat.zeroBoundaries T)).comp v :=
    MvPolynomial.algHom_ext fun i => Ideal.Quotient.eq.2 (by
      obtain ⟨e, he, hde⟩ := exists_d_eq R a C c i
      refine ⟨e, he, hde.trans ?_⟩
      simp [u, v]
      rfl)
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun h f)

end

/-- If a relation among the `a` up to powers and boundaries does not vanish at the point `c` of
a field, then `1` bounds in the graph. -/
theorem exists_d_eq_one {L : Type u} [Field L] [Algebra k L] (c : σ → L) {f : MvPolynomial σ k}
    (hf : ∃ N : ℕ, ∃ b ∈ R.obj.deg 1, R.obj.d b = ((MvPolynomial.aeval a f) ^ N).1)
    (hc : MvPolynomial.aeval c f ≠ 0) :
    ∃ e ∈ (graphAlgebra R a L c).obj.deg 1, (graphAlgebra R a L c).obj.d e = 1 := by
  obtain ⟨N, b, hb, hdb⟩ := hf
  obtain ⟨e, he, hde⟩ := exists_d_eq_eval R a c (f ^ N)
  rw [← map_pow] at hdb
  have hmem : CommDGAlgCat.cyclesOfHom (fromCoeff R a L c) (MvPolynomial.aeval c (f ^ N)) ∈
      CommDGAlgCat.zeroBoundaries (graphAlgebra R a L c) := by
    refine ⟨e + (fromBase R a L c).hom.toAlgHom b,
      add_mem he ((fromBase R a L c).hom.map_mem hb), ?_⟩
    rw [map_add, hde, ← (fromBase R a L c).hom.map_d, hdb, sub_add_cancel]
    rfl
  have hne : MvPolynomial.aeval c (f ^ N) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ hc
  have h := Ideal.mul_mem_left _
    (CommDGAlgCat.cyclesOfHom (fromCoeff R a L c) (MvPolynomial.aeval c (f ^ N))⁻¹) hmem
  rw [← map_mul, inv_mul_cancel₀ hne, map_one] at h
  exact h

variable {C : Type u} [CommRing C] [Algebra k C] (c : σ → C)

/-- The graph of a semifree algebra has a semifree cover to which the map from `R` and any map of a
semifree algebra to `C` lift, and in which cycles bound as soon as their images do. -/
theorem exists_semifree_cover (hR : IsSemifree R) :
    ∃ (S : CommDGAlgCat.{u} k) (φ : R ⟶ S) (π : S ⟶ graphAlgebra R a C c),
      IsSemifree S ∧ φ ≫ π = fromBase R a C c ∧
      (∀ Q : CommDGAlgCat.{u} k, IsSemifree Q → ∀ p : Q ⟶ CommDGAlgCat.ofAlgebra k C,
        ∃ q : Q ⟶ S, q ≫ π = p ≫ fromCoeff R a C c) ∧
      ∀ x ∈ S.obj.deg 0, S.obj.d x = 0 →
        ∀ t ∈ (graphAlgebra R a C c).obj.deg 1,
          (graphAlgebra R a C c).obj.d t = π.hom.toAlgHom x →
            ∃ b ∈ S.obj.deg 1, S.obj.d b = x := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  obtain ⟨E, π, hφ, hs, hk⟩ := CellExtension.exists_factorization (fromBase R a C c)
    (fun m hm x hx => G.eq_zero_of_neg hm hx)
    (eq_zero_of_neg R a c fun m hm x hx => G.eq_zero_of_neg hm hx)
  refine ⟨E.total, E.incl, π, CellExtension.isSemifree_total E hR, hφ, fun Q hQ p => ?_,
    fun x hx hdx t ht hdt => CommDGAlgCat.exists_d_eq_of_acyclicSurjection π hs hk hx hdx ht hdt⟩
  obtain ⟨H⟩ := FreeGenerators.nonempty_of_isSemifree hQ
  obtain ⟨q, hq⟩ := H.exists_lift (J := PUnit.{1}) (fun _ => π)
    (fun _ => p ≫ fromCoeff R a C c)
    (fun i => by
      obtain ⟨b, hb, hpb⟩ := hs _ _ ((p ≫ fromCoeff R a C c).hom.map_mem (H.gen_mem i))
      exact ⟨b, hb, fun _ => hpb⟩)
    (fun m b hb h0 hd => by
      obtain ⟨w, hw, hw0, hdw⟩ := hk _ b hb (h0 PUnit.unit) hd
      exact ⟨w, by simpa using hw, fun _ => hw0, hdw⟩)
  exact ⟨q, hq PUnit.unit⟩

end DerivedGeometry.graphAlgebra

end
