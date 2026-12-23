/-
Localising at quantum determinants and inverting the moment map factors.
-/
import Canon.QuantumGroup.QuantumQuiver.Localization
import Canon.Lemmas.ChainFactorization.ReflectionQDet.MomentFactor
import Canon.Lemmas.ChainFactorization.ReflectionQDet.LoopProduct

/-!
# The two presentations of `D_q(Mat(Q, d))°`

The localisation at the quantum determinants has the universal property of a localisation, and is
isomorphic to the algebra in which inverse matrices of the moment map factors are adjoined.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup

open QuiverFrobenius BraidedCopies

variable {k : Type*} [CommRing k] {q : kˣ} {B C : Type*} [Ring B] [Algebra k B] [Ring C]
  [Algebra k C]

/-- A homomorphism carries quantum determinants to quantum determinants. -/
theorem map_reflectionQDet (f : B →ₐ[k] C) {N : ℕ} (A : Matrix (Fin N) (Fin N) B) :
    f (reflectionQDet q A) = reflectionQDet q (A.map f) := by
  have hb : ∀ {m : ℕ} (i j : Fin m), (braiding q i j :
      Matrix (Fin m → Fin N) (Fin m → Fin N) B).map f = braiding q i j := fun i j => by
    ext r s
    simp [braiding, onLegPair, apply_ite f]
  have hc : ∀ p (hp : p < N), (braidedCopy (m := N) q A p hp).map f =
      braidedCopy q (A.map f) p hp := by
    intro p
    induction p with
    | zero =>
      intro hp
      ext r s
      simp [braidedCopy, onLeg, apply_ite f]
    | succ p ih =>
      intro hp
      simp only [braidedCopy, Matrix.map_mul, Matrix.map_sub f (map_sub f), hb, ih,
        Matrix.map_smul f _ (map_smul f _), map_one_matrix]
  have hp : (braidedProduct q A).map f = braidedProduct q (A.map f) := by
    rw [braidedProduct, braidedProduct, ← AlgHom.mapMatrix_apply, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun p _ => hc p p.isLt)
  simp only [reflectionQDet, map_sum, map_smul, ← hp, Matrix.map_apply]

/-- Reindexing along an equality of sizes does not change the quantum determinant. -/
theorem reflectionQDet_cast {N M : ℕ} (h : M = N) (A : Matrix (Fin N) (Fin N) B) :
    reflectionQDet q (A.submatrix (Fin.cast h) (Fin.cast h)) = reflectionQDet q A := by
  subst h
  rfl

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

/-- A homomorphism carries the inverted elements to the inverted elements. -/
theorem map_factorQDet (f : B →ₐ[k] C) (G : Q.MatrixFamily d B) (x : Q.I₁ ⊕ Q.I₁) :
    f (factorQDet q G x) = factorQDet q (fun y => (G y).map f) x := by
  cases x <;> simp only [factorQDet, Sum.elim_inl, Sum.elim_inr, apply_ite f, map_mul,
    map_reflectionQDet, ← Matrix.submatrix_map, map_sourceFactor, map_targetFactor]

variable [LinearOrder Q.I₁]

/-- The two factors of an arrow are invertible exactly when the elements inverted at its two ends
are. -/
theorem isUnit_factors_iff {G : Q.MatrixFamily d B} (h : IsQuiverFamily q G) (e : Q.I₁) :
    IsUnit (sourceFactor ((q : k) - ↑q⁻¹) G e) ∧ IsUnit (targetFactor ((q : k) - ↑q⁻¹) G e) ↔
      IsUnit (factorQDet q G (.inl e)) ∧ IsUnit (factorQDet q G (.inr e)) := by
  by_cases he : Q.s e = Q.t e
  · set A : Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B :=
      (G (.inl e)).submatrix id (Fin.cast (congrArg d he))
    set D : Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B :=
      (G (.inr e)).submatrix (Fin.cast (congrArg d he)) id
    have hp : IsLoopPair q A D := h.loop e he
    have hs : sourceFactor ((q : k) - ↑q⁻¹) G e = A := by
      unfold sourceFactor
      rw [dif_pos he]
    have ht : targetFactor ((q : k) - ↑q⁻¹) G e =
        D.submatrix (Fin.cast (congrArg d he.symm)) (Fin.cast (congrArg d he.symm)) := by
      unfold targetFactor
      rw [dif_pos he]
      rfl
    have hu : IsUnit (D.submatrix (Fin.cast (congrArg d he.symm))
        (Fin.cast (congrArg d he.symm))) ↔ IsUnit D := by
      exact isUnit_map_iff (Matrix.reindexAlgEquiv k B (finCongr (congrArg d he))) D
    simp only [factorQDet, Sum.elim_inl, Sum.elim_inr, if_pos he, hs, ht, reflectionQDet_cast,
      and_self]
    rw [hu, isUnit_loopPair_iff hp]
  · let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
    let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
    have hp : IsEdgePair q X D := h.edge e he
    have hs : sourceFactor ((q : k) - ↑q⁻¹) G e = 1 + ((q : k) - ↑q⁻¹) • (X * D) := by
      unfold sourceFactor
      rw [dif_neg he]
    have ht : targetFactor ((q : k) - ↑q⁻¹) G e = 1 + ((q : k) - ↑q⁻¹) • (D * X) := by
      unfold targetFactor
      rw [dif_neg he]
    simp only [factorQDet, Sum.elim_inl, Sum.elim_inr, if_neg he, hs, ht]
    rw [isUnit_sourceFactor_iff_qDet hp, isUnit_targetFactor_iff_qDet hp]

namespace DetLocalizedQuantumQuiverAlgebra

variable (q Q d)

/-- The inverse of the element inverted at one end of an arrow. -/
def genInv (x : Q.I₁ ⊕ Q.I₁) : DetLocalizedQuantumQuiverAlgebra q Q d :=
  RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (.inr x))

variable {q Q d}

/-- The generators satisfy the relations of the quiver. -/
theorem isQuiverFamily_gen : IsQuiverFamily q (gen q Q d) :=
  (quiverRelation_map_iff
    (G := fun x => Matrix.of fun i j =>
      FreeAlgebra.ι k (.inl ⟨x, (i, j)⟩ : Q.Entry d ⊕ (Q.I₁ ⊕ Q.I₁)))
    (RingQuot.mkAlgHom k _)).1 fun _ _ r => RingQuot.mkAlgHom_rel k (Or.inl r)

/-- The relations make `genInv` a two-sided inverse. -/
theorem factorQDet_mul_genInv (x : Q.I₁ ⊕ Q.I₁) :
    factorQDet q (gen q Q d) x * genInv q Q d x = 1 ∧
      genInv q Q d x * factorQDet q (gen q Q d) x = 1 := by
  let G : Q.MatrixFamily d (FreeAlgebra k (Q.Entry d ⊕ (Q.I₁ ⊕ Q.I₁))) :=
    fun x => Matrix.of fun i j => FreeAlgebra.ι k (.inl ⟨x, (i, j)⟩)
  let s : FreeAlgebra k (Q.Entry d ⊕ (Q.I₁ ⊕ Q.I₁)) →
      FreeAlgebra k (Q.Entry d ⊕ (Q.I₁ ⊕ Q.I₁)) → Prop :=
    fun a b => DetLocalizedRelation q G (fun x => FreeAlgebra.ι k (.inr x)) a b
  have h1 := RingQuot.mkAlgHom_rel k (s := s)
    (x := factorQDet q G x * FreeAlgebra.ι k (.inr x)) (y := 1) (Or.inr ⟨x, Or.inl rfl, rfl⟩)
  have h2 := RingQuot.mkAlgHom_rel k (s := s)
    (x := FreeAlgebra.ι k (.inr x) * factorQDet q G x) (y := 1) (Or.inr ⟨x, Or.inr rfl, rfl⟩)
  rw [map_mul, map_one, map_factorQDet] at h1 h2
  exact ⟨h1, h2⟩

/-- The inverted elements are units of the localisation. -/
theorem isUnit_factorQDet (x : Q.I₁ ⊕ Q.I₁) : IsUnit (factorQDet q (gen q Q d) x) :=
  isUnit_iff_exists.2 ⟨_, (factorQDet_mul_genInv x).1, (factorQDet_mul_genInv x).2⟩

/-- The homomorphism of a family satisfying the relations whose determinants are units. -/
def lift (G : Q.MatrixFamily d B) (hG : IsQuiverFamily q G)
    (hu : ∀ x, IsUnit (factorQDet q G x)) : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
      (Sum.elim (fun e => G e.1 e.2.1 e.2.2) fun x => ((hu x).unit⁻¹ : Bˣ)), fun a b r => by
    set f := FreeAlgebra.lift k
      (Sum.elim (fun e : Q.Entry d => G e.1 e.2.1 e.2.2) fun x => ((hu x).unit⁻¹ : Bˣ).val)
    have hf : (fun x => (Matrix.of fun i j =>
        FreeAlgebra.ι k (.inl ⟨x, (i, j)⟩ : Q.Entry d ⊕ (Q.I₁ ⊕ Q.I₁))).map f) = G := by
      funext x
      ext i j
      simp [f]
    rcases r with r | ⟨x, hx, rfl⟩
    · refine (quiverRelation_map_iff f).2 ?_ a b r
      rwa [hf]
    · rcases hx with rfl | rfl <;>
        simp only [map_mul, map_one, map_factorQDet, hf] <;> simp [f]⟩

/-- The homomorphism sends the generators to the family. -/
@[simp]
theorem lift_gen (G : Q.MatrixFamily d B) (hG : IsQuiverFamily q G)
    (hu : ∀ x, IsUnit (factorQDet q G x)) (x i j) : lift G hG hu (gen q Q d x i j) = G x i j := by
  simp only [lift, gen]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Homomorphisms out of the localisation agreeing on the generators are equal. -/
theorem algHom_ext {f g : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B}
    (h : ∀ x i j, f (gen q Q d x i j) = g (gen q Q d x i j)) : f = g := by
  have hinv : ∀ y, f (genInv q Q d y) = g (genInv q Q d y) := by
    intro y
    have e : f (factorQDet q (gen q Q d) y) = g (factorQDet q (gen q Q d) y) := by
      rw [map_factorQDet, map_factorQDet]
      congr 1
      funext x
      ext i j
      exact h x i j
    obtain ⟨h1, h2⟩ := factorQDet_mul_genInv (q := q) (Q := Q) (d := d) y
    calc f (genInv q Q d y)
        = f (genInv q Q d y) * (g (factorQDet q (gen q Q d) y) * g (genInv q Q d y)) := by
          rw [← map_mul g, h1, map_one, mul_one]
      _ = g (genInv q Q d y) := by rw [← e, ← mul_assoc, ← map_mul, h2, map_one, one_mul]
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext ?_))
  rintro (⟨x, i, j⟩ | y)
  · exact h x i j
  · exact hinv y

/-- The factors of every arrow are invertible in the localisation. -/
theorem isUnit_factors (e : Q.I₁) :
    IsUnit (sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e) ∧
      IsUnit (targetFactor ((q : k) - ↑q⁻¹) (gen q Q d) e) :=
  (isUnit_factors_iff isQuiverFamily_gen e).2 ⟨isUnit_factorQDet _, isUnit_factorQDet _⟩

/-- The generators with the inverse factors are a localised family. -/
theorem isLocalizedFamily_gen : IsLocalizedFamily q (gen q Q d)
    (fun e => Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e))
    (fun e => Ring.inverse (targetFactor ((q : k) - ↑q⁻¹) (gen q Q d) e)) :=
  { isQuiverFamily_gen with
    source_mul := fun e => Ring.mul_inverse_cancel _ (isUnit_factors e).1
    mul_source := fun e => Ring.inverse_mul_cancel _ (isUnit_factors e).1
    target_mul := fun e => Ring.mul_inverse_cancel _ (isUnit_factors e).2
    mul_target := fun e => Ring.inverse_mul_cancel _ (isUnit_factors e).2 }

/-- In the presentation by inverse matrices the inverted elements are units. -/
theorem isUnit_factorQDet_localized (x : Q.I₁ ⊕ Q.I₁) :
    IsUnit (factorQDet q (LocalizedQuantumQuiverAlgebra.gen q Q d) x) := by
  have h := QuiverFrobenius.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  have h' := fun e => (isUnit_factors_iff h.toIsQuiverFamily e).1
    ⟨isUnit_iff_exists.2 ⟨_, h.source_mul e, h.mul_source e⟩,
      isUnit_iff_exists.2 ⟨_, h.target_mul e, h.mul_target e⟩⟩
  rcases x with e | e
  exacts [(h' e).1, (h' e).2]

variable (q Q d)

/-- The presentation by inverse matrices is the localisation at the quantum determinants. -/
def localizationEquiv :
    LocalizedQuantumQuiverAlgebra q Q d ≃ₐ[k] DetLocalizedQuantumQuiverAlgebra q Q d :=
  AlgEquiv.ofAlgHom (localizedLift _ _ _ isLocalizedFamily_gen)
    (lift _ QuiverFrobenius.isLocalizedFamily_gen.toIsQuiverFamily isUnit_factorQDet_localized)
    (algHom_ext fun x i j => by simp)
    (localizedAlgHom_ext fun x i j => by simp)

/-- The isomorphism fixes the generators. -/
@[simp]
theorem localizationEquiv_gen (x i j) :
    localizationEquiv q Q d (LocalizedQuantumQuiverAlgebra.gen q Q d x i j) =
      gen q Q d x i j := by
  simp [localizationEquiv]

end DetLocalizedQuantumQuiverAlgebra

end QuantumGroup

end
