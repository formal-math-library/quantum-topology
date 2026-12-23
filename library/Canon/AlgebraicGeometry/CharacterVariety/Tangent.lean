import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Tangent spaces of representation varieties

Tangent vectors of the representation scheme of `Γ` in `G` at a representation `ρ` give cocycles of
`Γ` with values in the Lie algebra of `G`, and cocycles give tangent vectors.  The centralizer of
`ρ` acts on both.  The good and the scheme smooth representations are defined here, too, with their
classes in the character variety.
-/

open MvPolynomial TrivSqZeroExt CategoryTheory groupCohomology

noncomputable section

universe u

namespace Matrix.GeneralLinearGroup

variable {n k : Type u} [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k]
  {Γ : Type u} [Group Γ] {G : Subgroup (GL n k)}

private def dn (a b : k) : DualNumber k := (a, b)

private def dualMat (A B : Matrix n n k) : Matrix n n (DualNumber k) :=
  Matrix.of fun i j => dn (A i j) (B i j)



omit [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] in
@[simp] private lemma dualMat_apply (A B : Matrix n n k) (i j : n) :
    dualMat A B i j = dn (A i j) (B i j) := rfl


private def dualMatHom : DualNumber (Matrix n n k) →* Matrix n n (DualNumber k) where
  toFun x := dualMat x.fst x.snd
  map_one' := by
    change dualMat (1 : Matrix n n k) 0 = 1
    ext i j <;> by_cases h : i = j <;>
      simp only [h, dualMat_apply, dn, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.zero_apply,
        Matrix.one_apply, ↓reduceIte, ne_eq, not_false_eq_true, fst_mk, snd_mk, fst_one, snd_one,
        fst_zero, snd_zero]
  map_mul' x y := by
    change dualMat (x.fst * y.fst) (x.fst * y.snd + x.snd * y.fst) =
      dualMat x.fst x.snd * dualMat y.fst y.snd
    refine Eq.symm ?_
    ext i j
    · simp only [dualMat_apply, Matrix.mul_apply, fst_sum]
      exact Finset.sum_congr rfl fun l _ => rfl
    · simp only [dualMat_apply, Matrix.mul_apply, snd_sum, Matrix.add_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => rfl

private def constGL (g : GL n k) : GL n (DualNumber k) :=
  ⟨dualMat g 0, dualMat ((g⁻¹ : GL n k) : Matrix n n k) 0,
    (map_mul (M := DualNumber (Matrix n n k)) dualMatHom ((g : Matrix n n k), 0)
        (((g⁻¹ : GL n k) : Matrix n n k), 0)).symm.trans
      ((congrArg dualMatHom (TrivSqZeroExt.ext (Units.mul_inv g) (by
        change (g : Matrix n n k) * 0 + 0 * ((g⁻¹ : GL n k) : Matrix n n k) = 0
        rw [mul_zero, zero_mul, add_zero]))).trans (map_one dualMatHom)),
    (map_mul (M := DualNumber (Matrix n n k)) dualMatHom (((g⁻¹ : GL n k) : Matrix n n k), 0)
        ((g : Matrix n n k), 0)).symm.trans
      ((congrArg dualMatHom (TrivSqZeroExt.ext (Units.inv_mul g) (by
        change ((g⁻¹ : GL n k) : Matrix n n k) * 0 + 0 * (g : Matrix n n k) = 0
        rw [mul_zero, zero_mul, add_zero]))).trans (map_one dualMatHom))⟩

private def oneAddEps (X : Matrix n n k) : GL n (DualNumber k) :=
  ⟨dualMat 1 X, dualMat 1 (-X),
    (map_mul (M := DualNumber (Matrix n n k)) dualMatHom (1, X) (1, -X)).symm.trans
      ((congrArg dualMatHom (TrivSqZeroExt.ext (mul_one (1 : Matrix n n k)) (by
        change (1 : Matrix n n k) * -X + X * 1 = 0
        rw [one_mul, mul_one, neg_add_cancel]))).trans (map_one dualMatHom)),
    (map_mul (M := DualNumber (Matrix n n k)) dualMatHom (1, -X) (1, X)).symm.trans
      ((congrArg dualMatHom (TrivSqZeroExt.ext (mul_one (1 : Matrix n n k)) (by
        change (1 : Matrix n n k) * X + -X * 1 = 0
        rw [one_mul, mul_one, add_neg_cancel]))).trans (map_one dualMatHom))⟩

variable (G) in
private def oneAddEpsEquiv :
    lieAlgebra G ≃ {X : Matrix n n k // oneAddEps X ∈ points G (DualNumber k)} :=
  have aeval_dual : ∀ (a v : n × n → k) (p : MvPolynomial (n × n) k),
      aeval (fun i => dn (a i) (v i)) p = dn (eval a p) (∑ i, eval a (pderiv i p) * v i) := by
    intro a v p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, algebraMap_eq_inl]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp only [fst_inl, eval_C, dn, fst_mk]
      · simp only [snd_inl, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero, dn, snd_mk]
    | add p q hp hq =>
      rw [map_add, hp, hq]
      refine TrivSqZeroExt.ext (show eval a p + eval a q = eval a (p + q) by rw [map_add]) ?_
      show (∑ i, eval a (pderiv i p) * v i) + ∑ i, eval a (pderiv i q) * v i =
        ∑ i, eval a (pderiv i (p + q)) * v i
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hs : ∑ j, eval a p * eval a (pderiv j (X i : MvPolynomial (n × n) k)) * v j =
          eval a p * v i := by
        rw [Finset.sum_eq_single i
          (fun j _ hj => by simp only [pderiv_X_of_ne (Ne.symm hj), map_zero, mul_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp only [pderiv_X, Pi.single_eq_same, map_one, mul_one]
      rw [map_mul, hp, aeval_X]
      refine TrivSqZeroExt.ext (show eval a p * a i = eval a (p * X i) by
        simp only [map_mul, eval_X]) ?_
      change eval a p * v i + (∑ j, eval a (pderiv j p) * v j) * a i =
        ∑ j, eval a (pderiv j (p * X i)) * v j
      simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, hs,
        Finset.sum_mul]
      rw [add_comm]
      exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => by ring) rfl
  have key : ∀ X : Matrix n n k, oneAddEps X ∈ points G (DualNumber k) ↔ X ∈ lieAlgebra G :=
    fun X => by
      change (∀ q ∈ vanishingIdeal k
        {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2},
        aeval (fun ij : n × n => dn ((1 : Matrix n n k) ij.1 ij.2) (X ij.1 ij.2)) q = 0) ↔ _
      simp only [aeval_dual, mem_lieAlgebra]
      exact ⟨fun h p hp => congrArg snd (h p fun x ⟨g, hg, e⟩ => by subst e; exact hp g hg),
        fun h q hq => TrivSqZeroExt.ext (hq _ ⟨1, G.one_mem, rfl⟩)
          (h q fun g hg => hq _ ⟨g, hg, rfl⟩)⟩
  { toFun := fun X => ⟨X, (key X).2 X.2⟩
    invFun := fun X => ⟨X, (key X).1 X.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private def constGLPoint (g : G) : points G (DualNumber k) :=
  ⟨constGL g, by
    intro q hq
    change aeval (algebraMap k (DualNumber k) ∘ fun ij : n × n => ((g : GL n k) : Matrix n n k)
      ij.1 ij.2) q = 0
    rw [aeval_algebraMap_apply, hq _ ⟨g, g.2, rfl⟩, map_zero]⟩

/-- The adjoint representation of `G` on its Lie algebra, `X ↦ g X g⁻¹`. -/
def adRepresentation (G : Subgroup (GL n k)) : Representation k G (lieAlgebra G) where
  toFun g := ((LinearMap.mulLeft k ((g : GL n k) : Matrix n n k)).comp
    (LinearMap.mulRight k (((g : GL n k)⁻¹ : GL n k) : Matrix n n k))).restrict fun X hX => by
      have hm : ∀ A B C D : Matrix n n k,
          dualMat A B * dualMat C D = dualMat (A * C) (A * D + B * C) :=
        fun A B C D => (map_mul (M := DualNumber (Matrix n n k)) dualMatHom (A, B) (C, D)).symm
      have hc : constGL (g : GL n k) * oneAddEps X * (constGL (g : GL n k))⁻¹ =
          oneAddEps (((g : GL n k) : Matrix n n k) *
            (X * (((g : GL n k)⁻¹ : GL n k) : Matrix n n k))) := by
        refine Units.ext ?_
        change dualMat ((g : GL n k) : Matrix n n k) 0 * dualMat 1 X *
            dualMat (((g : GL n k)⁻¹ : GL n k) : Matrix n n k) 0 =
          dualMat 1 (((g : GL n k) : Matrix n n k) *
            (X * (((g : GL n k)⁻¹ : GL n k) : Matrix n n k)))
        rw [hm, hm]
        congr 1 <;> simp only [mul_one, mul_zero, add_zero, zero_add, Matrix.mul_assoc,
          Units.mul_inv]
      have hg : constGL (g : GL n k) ∈ points G (DualNumber k) := (constGLPoint g).2
      have hX' : oneAddEps X ∈ points G (DualNumber k) := (oneAddEpsEquiv G ⟨X, hX⟩).2
      have h : oneAddEps (((g : GL n k) : Matrix n n k) *
          (X * (((g : GL n k)⁻¹ : GL n k) : Matrix n n k))) ∈ points G (DualNumber k) := by
        rw [← hc]
        exact mul_mem (mul_mem hg hX') (inv_mem hg)
      exact id ((oneAddEpsEquiv G).symm ⟨_, h⟩).2
  map_one' := by
    ext
    simp only [OneMemClass.coe_one, Units.val_one, LinearMap.mulLeft_one, inv_one,
      LinearMap.mulRight_one, LinearMap.comp_id, LinearMap.coe_restrict_apply, LinearMap.id_coe,
      id_eq, Module.End.one_apply]
  map_mul' g h := by
    ext X : 2
    change ((g * h : G) : GL n k) * ((X : Matrix n n k) * ((((g * h : G) : GL n k)⁻¹ : GL n k) :
        Matrix n n k)) = ((g : GL n k) : Matrix n n k) * ((((h : GL n k) : Matrix n n k) *
          ((X : Matrix n n k) * (((h : GL n k)⁻¹ : GL n k) : Matrix n n k))) *
            (((g : GL n k)⁻¹ : GL n k) : Matrix n n k))
    simp only [Subgroup.coe_mul, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

/-- The representation of `Γ` on the Lie algebra of `G` by `ρ` and the adjoint representation. -/
abbrev adRep (ρ : Γ →* G) : Rep k Γ := Rep.of ((adRepresentation G).comp ρ)

/-- The representation `ρ` as a point of the representation scheme: the homomorphism from `R(Γ, G)`
to `k` that takes the coordinates of `γ` to the entries of the matrix `ρ γ`. -/
abbrev repPoint (ρ : Γ →* G) : RepresentationAlgebra Γ G →ₐ[k] k :=
  RepresentationAlgebra.lift ((toPoints G).comp ρ)


/-- The representation `ρ` is good: it is irreducible, and the centralizer of its image is the
centre of `G`. -/
def IsGoodRep (ρ : Γ →* G) : Prop := IsIrreducibleRep ρ ∧ repCentralizer ρ = Subgroup.center G

variable (Γ G) in
/-- The set of the good representations. -/
def goodLocus : Set (Γ →* G) := {ρ | IsGoodRep ρ}

variable (Γ G) in
/-- The conjugacy classes of the good representations. -/
def GoodCharacterVariety : Type _ :=
  Quotient ((repConjSetoid Γ G).comap ((↑) : goodLocus Γ G → Γ →* G))


/-- The representation `ρ` is scheme smooth: the representation scheme has a regular local ring at
the point `ρ`. -/
def IsSchemeSmoothRep (ρ : Γ →* G) : Prop :=
  haveI := RingHom.ker_isPrime (repPoint ρ)
  IsRegularLocalRing (Localization.AtPrime (RingHom.ker (repPoint ρ)))

variable (Γ G) in
/-- The set of the scheme smooth representations. -/
def schemeSmoothLocus : Set (Γ →* G) := {ρ | IsSchemeSmoothRep ρ}

variable (Γ G) in
/-- The set `X_G^s(Γ)` of those points of the character variety `X_G(Γ)` that are the class of at
least one scheme smooth representation `Γ → G`.

Two representations have the same class when every invariant function agrees on them; they need not
be conjugate. One scheme smooth member is enough: other members of the class may be singular points
of the representation scheme, also the one whose orbit is closed. So a point of this set need not be
a smooth point of the variety `X_G(Γ)`.

See more: standard textbooks
See more: sikora-character-varieties p.26
Convention: `k` is any field, `Γ` any group, `G` any subgroup of `GL_n(k)`. In the source `k` is `ℂ` and `G` a reductive algebraic group; there the points of `characterVariety Γ G` are those of the quotient variety `Hom(Γ, G)//G`. In the other cases they are only a default. -/
def schemeSmoothCharacterLocus : Set (characterVariety Γ G) :=
  characterVariety.ofRep '' schemeSmoothLocus Γ G


/-- The tangent space of the representation scheme at `ρ`: the derivations from `R(Γ, G)` to `k`, on
which `R(Γ, G)` acts through the point `ρ`. -/
def repTangentSpace (ρ : Γ →* G) : Submodule k (RepresentationAlgebra Γ G →ₗ[k] k) where
  carrier := {τ | ∀ a b, τ (a * b) = repPoint ρ a * τ b + repPoint ρ b * τ a}
  add_mem' {τ τ'} h h' a b := by simp only [LinearMap.add_apply, h a b, h' a b]; ring
  zero_mem' a b := by simp only [LinearMap.zero_apply, mul_zero, add_zero]
  smul_mem' c τ h a b := by simp only [LinearMap.smul_apply, h a b, smul_eq_mul]; ring



omit [IsAlgClosed k] in
@[simp] private lemma lift_mk_X {A : Type u} [CommRing A] [Algebra k A] (ρ' : Γ →* points G A)
    (x : Γ × n × n) : RepresentationAlgebra.lift ρ' (Ideal.Quotient.mk _ (X x)) =
      ((ρ' x.1 : GL n A) : Matrix n n A) x.2.1 x.2.2 :=
  aeval_X _ x

omit [IsAlgClosed k] in
@[simp] private lemma repPoint_mk (ρ : Γ →* G) (x : Γ × n × n) :
    repPoint ρ (Ideal.Quotient.mk _ (X x)) = ((ρ x.1 : GL n k) : Matrix n n k) x.2.1 x.2.2 :=
  aeval_X _ x


private def dualLift (ρ : Γ →* G) (τ : repTangentSpace ρ) :
    RepresentationAlgebra Γ G →ₐ[k] DualNumber k :=
  have tau_one : τ.1 1 = 0 := by simpa only [mul_one, map_one, one_mul, left_eq_add] using τ.2 1 1
  { toFun := fun a => dn (repPoint ρ a) (τ.1 a)
    map_one' := TrivSqZeroExt.ext (map_one _) tau_one
    map_mul' := fun a b => TrivSqZeroExt.ext (map_mul _ a b) (by
      change τ.1 (a * b) = repPoint ρ a * τ.1 b + τ.1 a * repPoint ρ b
      rw [τ.2 a b]; ring)
    map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
    map_add' := fun a b => TrivSqZeroExt.ext (map_add _ a b) (map_add _ a b)
    commutes' := fun c => TrivSqZeroExt.ext (AlgHom.commutes _ c) (by
      simp only [dn, Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_eq_mul, mul_one,
        tau_one, mul_zero, snd_mk, snd_smul, snd_one]) }



omit [IsAlgClosed k] in
@[simp] private lemma dualLift_apply (ρ : Γ →* G) (τ : repTangentSpace ρ)
    (a : RepresentationAlgebra Γ G) :
    dualLift ρ τ a = dn (repPoint ρ a) (τ.1 a) := rfl


/-- The cocycle `γ ↦ τ(X_γ) ρ(γ)⁻¹` of a tangent vector `τ` at `ρ`, where `X_γ` is the matrix of the
coordinates of `γ`. -/
def tangentToCocycle (ρ : Γ →* G) : repTangentSpace ρ →ₗ[k] cocycles₁ (adRep ρ) where
  toFun τ := ⟨fun γ => ⟨(RepresentationAlgebra.universalMatrix γ).map
      (τ : RepresentationAlgebra Γ G →ₗ[k] k) * (((ρ γ : GL n k)⁻¹ : GL n k) : Matrix n n k), by
      have hm : ∀ A B C D : Matrix n n k,
          dualMat A B * dualMat C D = dualMat (A * C) (A * D + B * C) :=
        fun A B C D => (map_mul (M := DualNumber (Matrix n n k)) dualMatHom (A, B) (C, D)).symm
      have hM : oneAddEps ((RepresentationAlgebra.universalMatrix γ).map
          (τ : RepresentationAlgebra Γ G →ₗ[k] k) * (((ρ γ : GL n k)⁻¹ : GL n k) : Matrix n n k)) *
            constGL (ρ γ) ∈ points G (DualNumber k) := by
        intro q hq
        have h0 := congrArg (dualLift ρ τ)
          ((RepresentationAlgebra.universalRep (G := G) γ).2 q hq)
        rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h0
        refine (congrArg (fun F => aeval F q) (funext fun ij => ?_)).trans h0
        refine TrivSqZeroExt.ext ?_ ?_ <;>
          simp only [oneAddEps, RepresentationAlgebra.universalMatrix, constGL, Units.val_mul,
            hm, one_mul, mul_zero, Units.inv_mul_cancel_right, zero_add, dualMat_apply, dn,
            Matrix.map_apply, Matrix.of_apply, Prod.mk.eta, fst_mk, snd_mk,
            RepresentationAlgebra.universalRep, MonoidHom.codRestrict_apply, MonoidHom.coe_mk,
            OneHom.coe_mk, dualLift_apply, repPoint_mk]
      have hc : constGL ((ρ γ : G) : GL n k) ∈ points G (DualNumber k) := (constGLPoint (ρ γ)).2
      have h : oneAddEps ((RepresentationAlgebra.universalMatrix γ).map
          (τ : RepresentationAlgebra Γ G →ₗ[k] k) * (((ρ γ : GL n k)⁻¹ : GL n k) : Matrix n n k)) ∈
            points G (DualNumber k) := by
        simpa only [mul_inv_cancel_right] using mul_mem hM (inv_mem hc)
      exact id ((oneAddEpsEquiv G).symm ⟨_, h⟩).2⟩,
    (mem_cocycles₁_iff _).2 fun γ δ => Subtype.ext (by
      have tangent_mul : ∀ γ δ : Γ,
          (RepresentationAlgebra.universalMatrix (G := G) (γ * δ)).map
              (τ : RepresentationAlgebra Γ G →ₗ[k] k) =
            ((ρ γ : GL n k) : Matrix n n k) * (RepresentationAlgebra.universalMatrix δ).map
                (τ : RepresentationAlgebra Γ G →ₗ[k] k) +
              (RepresentationAlgebra.universalMatrix γ).map
                  (τ : RepresentationAlgebra Γ G →ₗ[k] k) * ((ρ δ : GL n k) : Matrix n n k) := by
        intro γ δ
        have hτ : ∀ a b, (τ : RepresentationAlgebra Γ G →ₗ[k] k) (a * b) =
            repPoint ρ a * τ.1 b + repPoint ρ b * τ.1 a := τ.2
        rw [RepresentationAlgebra.universalMatrix_mul]
        ext i j
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, hτ, Matrix.add_apply,
          Finset.sum_add_distrib, RepresentationAlgebra.universalMatrix, Matrix.of_apply,
          repPoint_mk]
        exact congrArg₂ _ rfl (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
      simp only [tangent_mul, map_mul, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul,
        Matrix.add_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left, adRepresentation,
        MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
        Submodule.coe_add, LinearMap.coe_restrict_apply, LinearMap.coe_comp,
        LinearMap.mulRight_apply, LinearMap.mulLeft_apply])⟩
  map_add' τ τ' := Subtype.ext (funext fun γ => Subtype.ext (by
    ext i j
    simp only [Submodule.coe_add, Matrix.mul_apply, Matrix.map_apply, LinearMap.add_apply,
      add_mul, Finset.sum_add_distrib, AddMemClass.mk_add_mk, Pi.add_apply, Matrix.add_apply]))
  map_smul' c τ := Subtype.ext (funext fun γ => Subtype.ext (by
    ext i j
    simp only [SetLike.val_smul, LinearMap.coe_smul, Matrix.mul_apply, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply, SetLike.mk_smul_mk,
      Matrix.smul_apply, Finset.mul_sum]))

private def cocycleRep (ρ : Γ →* G) (σ : cocycles₁ (adRep ρ)) :
    Γ →* points G (DualNumber k) where
  toFun γ := ⟨oneAddEps (σ.1 γ : Matrix n n k) * constGL (ρ γ),
    mul_mem (oneAddEpsEquiv G (σ.1 γ)).2 (constGLPoint (ρ γ)).2⟩
  map_one' := by
    have h1 : σ.1 1 = 0 := cocycles₁_map_one σ
    have hone : dualMat (1 : Matrix n n k) 0 = 1 := map_one dualMatHom
    refine Subtype.ext (Units.ext ?_)
    simp only [oneAddEps, h1, ZeroMemClass.coe_zero, hone, neg_zero, constGL, map_one,
      OneMemClass.coe_one, Units.val_one, inv_one, Units.val_mul, mul_one]
  map_mul' γ δ := by
    have hm : ∀ A B C D : Matrix n n k,
        dualMat A B * dualMat C D = dualMat (A * C) (A * D + B * C) :=
      fun A B C D => (map_mul (M := DualNumber (Matrix n n k)) dualMatHom (A, B) (C, D)).symm
    have h := congrArg Subtype.val ((mem_cocycles₁_iff σ.1).1 σ.2 γ δ)
    simp only [Submodule.coe_add, MonoidHom.comp_apply, adRepresentation,
      MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.restrict_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, oneAddEps, constGL, hm,
      map_mul, h]
    congr 1 <;> simp only [mul_zero, cocycles₁.val_eq_coe, Matrix.add_mul, Matrix.mul_assoc,
      Units.inv_mul_cancel_left, zero_add, one_mul]

private def cocycleToTangentFun (ρ : Γ →* G) (σ : cocycles₁ (adRep ρ)) : repTangentSpace ρ :=
  ⟨(TrivSqZeroExt.sndHom k k).comp (RepresentationAlgebra.lift (cocycleRep ρ σ)).toLinearMap,
    fun a b => by
      have hm : ∀ A B C D : Matrix n n k,
          dualMat A B * dualMat C D = dualMat (A * C) (A * D + B * C) :=
        fun A B C D => (map_mul (M := DualNumber (Matrix n n k)) dualMatHom (A, B) (C, D)).symm
      have hf : (TrivSqZeroExt.fstHom k k k).comp (RepresentationAlgebra.lift (cocycleRep ρ σ)) =
          repPoint ρ :=
        Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => by
          change (RepresentationAlgebra.lift (cocycleRep ρ σ) (Ideal.Quotient.mk _ (X x))).fst =
            repPoint ρ (Ideal.Quotient.mk _ (X x))
          rw [lift_mk_X, repPoint_mk]
          change ((dualMat 1 (σ.1 x.1 : Matrix n n k) *
            dualMat ((ρ x.1 : GL n k) : Matrix n n k) 0) x.2.1 x.2.2).fst = _
          rw [hm, dualMat_apply, Matrix.one_mul]; rfl)
      have hfa : ∀ c, (RepresentationAlgebra.lift (cocycleRep ρ σ) c).fst = repPoint ρ c :=
        fun c => DFunLike.congr_fun hf c
      show (RepresentationAlgebra.lift (cocycleRep ρ σ) (a * b)).snd =
        repPoint ρ a * (RepresentationAlgebra.lift (cocycleRep ρ σ) b).snd +
          repPoint ρ b * (RepresentationAlgebra.lift (cocycleRep ρ σ) a).snd
      rw [map_mul]
      change (RepresentationAlgebra.lift (cocycleRep ρ σ) a).fst *
          (RepresentationAlgebra.lift (cocycleRep ρ σ) b).snd +
        (RepresentationAlgebra.lift (cocycleRep ρ σ) a).snd *
          (RepresentationAlgebra.lift (cocycleRep ρ σ) b).fst = _
      rw [hfa, hfa]
      ring⟩



omit [IsAlgClosed k] in
@[simp] private lemma cocycleToTangentFun_apply (ρ : Γ →* G) (σ : cocycles₁ (adRep ρ))
    (a : RepresentationAlgebra Γ G) :
    (cocycleToTangentFun ρ σ : RepresentationAlgebra Γ G →ₗ[k] k) a =
      (RepresentationAlgebra.lift (cocycleRep ρ σ) a).snd := rfl


/-- The tangent vector at `ρ` of a cocycle `σ`: it takes the matrix of the coordinates of `γ` to
`σ(γ) ρ(γ)`. -/
def cocycleToTangent (ρ : Γ →* G) : cocycles₁ (adRep ρ) →ₗ[k] repTangentSpace ρ :=
  have cocycleRep_lift : ∀ (σ : cocycles₁ (adRep ρ)) (x : Γ × n × n),
      RepresentationAlgebra.lift (cocycleRep ρ σ) (Ideal.Quotient.mk _ (X x)) =
        dn (repPoint ρ (Ideal.Quotient.mk _ (X x)))
          (((σ.1 x.1 : Matrix n n k) * ((ρ x.1 : GL n k) : Matrix n n k)) x.2.1 x.2.2) := by
    intro σ x
    have hm : ∀ A B C D : Matrix n n k,
        dualMat A B * dualMat C D = dualMat (A * C) (A * D + B * C) :=
      fun A B C D => (map_mul (M := DualNumber (Matrix n n k)) dualMatHom (A, B) (C, D)).symm
    rw [lift_mk_X, repPoint_mk]
    change (dualMat 1 (σ.1 x.1 : Matrix n n k) * dualMat ((ρ x.1 : GL n k) : Matrix n n k) 0)
      x.2.1 x.2.2 = _
    rw [hm, dualMat_apply, Matrix.one_mul, Matrix.mul_zero, zero_add]
  have tangent_ext : ∀ {τ τ' : RepresentationAlgebra Γ G →ₗ[k] k}, τ ∈ repTangentSpace ρ →
      τ' ∈ repTangentSpace ρ →
      (∀ x, τ (Ideal.Quotient.mk _ (X x)) = τ' (Ideal.Quotient.mk _ (X x))) → τ = τ' := by
    intro τ τ' h h' he
    have hl : ∀ a b, τ (a * b) = repPoint ρ a * τ b + repPoint ρ b * τ a := h
    have hl' : ∀ a b, τ' (a * b) = repPoint ρ a * τ' b + repPoint ρ b * τ' a := h'
    have h1 : τ 1 = 0 := by simpa only [mul_one, map_one, one_mul, left_eq_add] using h 1 1
    have h1' : τ' 1 = 0 := by simpa only [mul_one, map_one, one_mul, left_eq_add] using h' 1 1
    refine LinearMap.ext fun a => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show Ideal.Quotient.mk _ (C c) = algebraMap k (RepresentationAlgebra Γ G) c from rfl,
        Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1, h1']
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p x hp => simp only [map_mul, hl, hl', hp, he]
  { toFun := cocycleToTangentFun ρ
    map_add' := fun σ σ' => Subtype.ext (tangent_ext (cocycleToTangentFun ρ _).2
      (add_mem (cocycleToTangentFun ρ σ).2 (cocycleToTangentFun ρ σ').2) fun x => by
        simp only [cocycleToTangentFun_apply, cocycleRep_lift, dn, Submodule.coe_add,
          cocycles₁.val_eq_coe, Pi.add_apply, Matrix.add_mul, Matrix.add_apply, snd_mk,
          LinearMap.add_apply])
    map_smul' := fun c σ => Subtype.ext (tangent_ext (cocycleToTangentFun ρ _).2
      (Submodule.smul_mem _ c (cocycleToTangentFun ρ σ).2) fun x => by
        simp only [cocycleToTangentFun_apply, cocycleRep_lift, dn, SetLike.val_smul,
          cocycles₁.val_eq_coe, Pi.smul_apply, Algebra.smul_mul_assoc, Matrix.smul_apply,
          smul_eq_mul, snd_mk, RingHom.id_apply, LinearMap.smul_apply]) }


/-- The action of the centralizer of `ρ` on the representation `adRep ρ` by conjugation. -/
def adCentralizerEnd (ρ : Γ →* G) : repCentralizer ρ →* End (adRep ρ) where
  toFun s := Rep.ofHom ⟨adRepresentation G s, fun γ => by
    have hc := Subgroup.mem_centralizer_iff.1 s.2 (ρ γ) (MonoidHom.mem_range.2 ⟨γ, rfl⟩)
    rw [MonoidHom.comp_apply, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul,
      ← map_mul, hc]⟩
  map_one' := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun X => by
    simp only [OneMemClass.coe_one, map_one, ConcreteCategory.hom_ofHom, Module.End.one_apply,
      End.one_def, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id, LinearMap.id_coe,
      id_eq]))
  map_mul' s t := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun X => by
    simp only [Subgroup.coe_mul, map_mul, ConcreteCategory.hom_ofHom, Module.End.mul_apply,
      End.mul_def, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Function.comp_apply]))

/-- The action of the centralizer of `ρ` on the first cohomology of `Γ` with coefficients in
`adRep ρ`. -/
def h1CentralizerAction (ρ : Γ →* G) : repCentralizer ρ →* End (H1 (adRep ρ)) :=
  (Functor.mapEnd (adRep ρ) (groupCohomology.functor k Γ 1)).comp (adCentralizerEnd ρ)


private def constPoint (A : Type u) [CommRing A] [Algebra k A] (g : G) : points G A :=
  ⟨Matrix.GeneralLinearGroup.map (algebraMap k A) (g : GL n k), fun q hq => by
    have h : (fun ij : n × n =>
        ((Matrix.GeneralLinearGroup.map (algebraMap k A) (g : GL n k) : GL n A) : Matrix n n A)
          ij.1 ij.2) = algebraMap k A ∘ fun ij : n × n => ((g : GL n k) : Matrix n n k) ij.1 ij.2 :=
      funext fun ij => Matrix.GeneralLinearGroup.map_apply _ ij.1 ij.2 _
    refine (congrArg (fun F => aeval F q) h).trans ?_
    rw [aeval_algebraMap_apply, hq _ ⟨g, g.2, rfl⟩, map_zero]⟩

private def conjAlgHom (g : G) : RepresentationAlgebra Γ G →ₐ[k] RepresentationAlgebra Γ G :=
  RepresentationAlgebra.lift
    ((MulAut.conj (constPoint _ g)).toMonoidHom.comp RepresentationAlgebra.universalRep)

/-- The action of the centralizer of `ρ` on the tangent space at `ρ`, given by the conjugation of
representations. -/
def tangentCentralizerAction (ρ : Γ →* G) :
    Representation k (repCentralizer ρ) (repTangentSpace ρ) :=
  have map_comp_conjAlgHom : ∀ {A : Type u} [CommRing A] [Algebra k A]
      (f : RepresentationAlgebra Γ G →ₐ[k] A) (g : G) (γ : Γ),
      (RepresentationAlgebra.universalMatrix γ).map (f.comp (conjAlgHom g)) =
        ((g : GL n k) : Matrix n n k).map (algebraMap k A) *
          (RepresentationAlgebra.universalMatrix γ).map f *
            ((g⁻¹ : GL n k) : Matrix n n k).map (algebraMap k A) := by
    intro A _ _ f g γ
    have hU : (RepresentationAlgebra.universalMatrix γ).map (conjAlgHom (Γ := Γ) g) =
        ((g : GL n k) : Matrix n n k).map (algebraMap k _) *
          RepresentationAlgebra.universalMatrix γ *
            ((g⁻¹ : GL n k) : Matrix n n k).map (algebraMap k _) := by
      ext i j
      exact lift_mk_X _ (γ, i, j)
    have hf : ⇑f ∘ ⇑(algebraMap k (RepresentationAlgebra Γ G)) = ⇑(algebraMap k A) :=
      funext f.commutes
    rw [AlgHom.coe_comp, ← Matrix.map_map, hU]
    change f.mapMatrix (_ * _ * _) = _
    rw [map_mul, map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
      Matrix.map_map, Matrix.map_map, hf]
  have conjAlgHom_one : conjAlgHom (Γ := Γ) (1 : G) = AlgHom.id k _ := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_)
    have h : (RepresentationAlgebra.universalMatrix γ).map (conjAlgHom (Γ := Γ) (1 : G)) =
        RepresentationAlgebra.universalMatrix γ := by
      have e := map_comp_conjAlgHom (AlgHom.id k (RepresentationAlgebra Γ G)) 1 γ
      rw [AlgHom.id_comp] at e
      rw [e]
      simp only [OneMemClass.coe_one, Units.val_one, inv_one, Matrix.map_one, map_zero, map_one,
        Matrix.one_mul, Matrix.mul_one, AlgHom.coe_id, Matrix.map_id]
    exact congrFun (congrFun h i) j
  have conjAlgHom_mul : ∀ g h : G,
      conjAlgHom (Γ := Γ) (g * h) = (conjAlgHom h).comp (conjAlgHom g) := by
    intro g h
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_)
    have e : (RepresentationAlgebra.universalMatrix γ).map (conjAlgHom (Γ := Γ) (g * h)) =
        (RepresentationAlgebra.universalMatrix γ).map ((conjAlgHom h).comp (conjAlgHom g)) := by
      have e₁ := map_comp_conjAlgHom (AlgHom.id k (RepresentationAlgebra Γ G)) (g * h) γ
      have e₂ := map_comp_conjAlgHom (AlgHom.id k (RepresentationAlgebra Γ G)) h γ
      rw [AlgHom.id_comp] at e₁ e₂
      rw [map_comp_conjAlgHom, e₁, e₂]
      simp only [Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul,
        Matrix.mul_assoc, AlgHom.coe_id, Matrix.map_id]
    exact congrFun (congrFun e i) j
  have repPoint_comp_conjAlgHom : ∀ s : repCentralizer ρ,
      (repPoint ρ).comp (conjAlgHom (s : G)) = repPoint ρ := by
    intro s
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun ⟨γ, i, j⟩ => ?_)
    have hc : ((s : G) : GL n k) * (ρ γ : GL n k) * ((s : G) : GL n k)⁻¹ = ρ γ := by
      rw [← Subgroup.coe_mul, ← Subgroup.mem_centralizer_iff.1 s.2 (ρ γ) ⟨γ, rfl⟩,
        Subgroup.coe_mul, mul_inv_cancel_right]
    have hU : (RepresentationAlgebra.universalMatrix γ).map (repPoint ρ) =
        ((ρ γ : GL n k) : Matrix n n k) := by
      ext a b
      exact repPoint_mk ρ (γ, a, b)
    have h := congrFun (congrFun (map_comp_conjAlgHom (repPoint ρ) s γ) i) j
    rw [hU, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id, Matrix.map_id,
      ← Units.val_mul, ← Units.val_mul, hc] at h
    exact h.trans (repPoint_mk ρ (γ, i, j)).symm
  { toFun := fun s =>
      { toFun := fun τ => ⟨τ.1 ∘ₗ (conjAlgHom (s : G)).toLinearMap, fun a b => by
          have hr := DFunLike.congr_fun (repPoint_comp_conjAlgHom s)
          have hτ : ∀ a b, τ.1 (a * b) = repPoint ρ a * τ.1 b + repPoint ρ b * τ.1 a := τ.2
          simp only [AlgHom.comp_apply] at hr
          simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
            hτ, hr]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    map_one' := LinearMap.ext fun τ => Subtype.ext (LinearMap.ext fun a => by
      change τ.1 (conjAlgHom (1 : G) a) = τ.1 a
      rw [conjAlgHom_one, AlgHom.id_apply])
    map_mul' := fun s t => LinearMap.ext fun τ => Subtype.ext (LinearMap.ext fun a => by
      change τ.1 (conjAlgHom ((s : G) * (t : G)) a) =
        τ.1 (conjAlgHom (t : G) (conjAlgHom (s : G) a))
      rw [conjAlgHom_mul, AlgHom.comp_apply]) }

/-- The action of the centralizer of `ρ` on the cocycles, by conjugation of their values. -/
def cocycleCentralizerAction (ρ : Γ →* G) :
    Representation k (repCentralizer ρ) (cocycles₁ (adRep ρ)) where
  toFun s := (mapCocycles₁ (MonoidHom.id Γ) (adCentralizerEnd ρ s)).hom
  map_one' := LinearMap.ext fun σ => cocycles₁_ext fun γ => by
    change (adCentralizerEnd ρ 1).hom (σ γ) = σ γ
    rw [map_one]; rfl
  map_mul' s t := LinearMap.ext fun σ => cocycles₁_ext fun γ => by
    change (adCentralizerEnd ρ (s * t)).hom (σ γ) =
      (adCentralizerEnd ρ s).hom ((adCentralizerEnd ρ t).hom (σ γ))
    rw [map_mul]; rfl


private abbrev localQuotient {A : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] (I : Ideal A) :
    Type u :=
  Localization.AtPrime P ⧸ I.map (algebraMap A (Localization.AtPrime P))

/-- Let `S` be the set of the points of the character variety of `Γ'` that are classes of good
representations and also classes of representations `ρ ∘ φ` with `ρ` a representation of `Γ`.  These
are the points of `S` at which the Zariski closure of `S` has a regular local ring. -/
def lagrangianLocus {Γ' : Type u} [Group Γ'] (φ : Γ' →* Γ) : Set (characterVariety Γ' G) :=
  let S := characterVariety.ofRep '' goodLocus Γ' G ∩
    Set.range fun ρ : Γ →* G => characterVariety.ofRep (ρ.comp φ)
  {x | x ∈ S ∧
    IsRegularLocalRing (@localQuotient _ _ x.asIdeal x.isMaximal.isPrime (⨅ y ∈ S, y.asIdeal))}

end Matrix.GeneralLinearGroup
