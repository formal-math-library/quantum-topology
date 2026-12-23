/-
The formal group of a module that is not free has no coordinate.
-/
import Canon.Lemmas.ComplementaryLemmas.Landweber.NilpotentHom
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PicardGroup

/-!
# Formal groups without a coordinate

The tangent space of the formal group of a module `L` is the dual module.  If the formal group has a
coordinate over the base ring, then its tangent space is free of rank one, and so is `L` if it is
invertible.
-/

noncomputable section

universe u

open CategoryTheory FormalGroup TensorProduct TrivSqZeroExt

namespace ComplementaryLemmas.Landweber

variable {R : Type u} [CommRing R] {L : Type u} [AddCommGroup L] [Module R L]

/-- The tangent vector of the formal group of `L` that belongs to a linear form on `L`. -/
def tangentHom (l : Module.Dual R L) : nilpotentHom R L
    ((restrictCommAlg (𝟙 (CommRingCat.of R))).obj (.of R (DualNumber R))) :=
  have h1 (c : R) (x : L) : (inr (l (c • x)) : DualNumber R) = inl c * inr (l x) := by
    rw [inl_mul_inr, map_smul]
  have h2 (x : L) : (inr (l x) : DualNumber R) ^ 2 = 0 := by rw [sq, inr_mul_inr]
  ⟨{ toFun x := (inr (l x) : DualNumber R)
     map_add' x y := (congrArg inr (map_add l x y)).trans (inr_add R (l x) (l y))
     map_smul' := h1 }, fun x ↦ ⟨2, h2 x⟩⟩

/-- Every formal group law adds tangent vectors. -/
theorem evalNilpotent_inr (F : FormalGroup R) (a b : R) :
    F.evalNilpotent (inr a : DualNumber R) (inr b) = inr (a + b) := by
  rw [evalNilpotent_eq_add F, inr_add]
  intro d h0 h1
  have hp (c : R) (n : ℕ) (hn : 2 ≤ n) : (inr c : DualNumber R) ^ n = 0 := by
    rw [← Nat.sub_add_cancel hn, pow_add, sq, inr_mul_inr, mul_zero]
  have hd (d : Fin 2 →₀ ℕ) {i j : ℕ} (hi : d 0 = i) (hj : d 1 = j) :
      d = Finsupp.single 0 i + Finsupp.single 1 j := by
    ext k
    fin_cases k <;> simp [hi, hj]
  rcases le_or_gt 2 (d 0) with h | h
  · rw [hp a _ h, zero_mul, mul_zero]
  rcases le_or_gt 2 (d 1) with h' | h'
  · rw [hp b _ h', mul_zero, mul_zero]
  interval_cases hi : d 0 <;> interval_cases hj : d 1
  · rw [hd d hi hj]
    simp [F.zero_constantCoeff]
  · exact absurd (hd d hi hj) (by simpa using h1)
  · exact absurd (hd d hi hj) (by simpa using h0)
  · rw [pow_one, pow_one, inr_mul_inr, mul_zero]

/-- If the formal group of a module has a coordinate over the base ring, then the dual module is
free of rank one. -/
theorem nonempty_dual_equiv {F : FGL R} (h : HasCoordinateLaw (𝟙 (CommRingCat.of R))
    (nilpotentHomFunctor (.of R) L) F) : Nonempty (Module.Dual R L ≃ₗ[R] R) := by
  obtain ⟨η⟩ := h
  let r := restrictCommAlg (𝟙 (CommRingCat.of R))
  let D : CommAlgCat.{u} R := .of R (DualNumber R)
  let p : D ⟶ .of R R := CommAlgCat.ofHom (TrivSqZeroExt.fstHom R R R)
  let σ (r : R) : D ⟶ D := CommAlgCat.ofHom (TrivSqZeroExt.map (r • LinearMap.id))
  -- the coordinate, as an additive bijection that is natural in the algebra
  let t (B : CommAlgCat.{u} R) : nilpotentHom R L (r.obj B) ≃+ F.toFormalGroup.NilpotentPoint B :=
    (η.app B).addMonCatIsoToAddEquiv
  have nat {B C : CommAlgCat.{u} R} (f : B ⟶ C) (x : nilpotentHom R L (r.obj B)) :
      (t C (((nilpotentHomFunctor (.of R) L).map (r.map f)).hom x)).1 = f.hom (t B x).1 :=
    congrArg (fun g ↦ (g.hom x).1) (η.hom.naturality f)
  -- tangent vectors go to tangent vectors
  have ht (x : nilpotentHom R L (r.obj D)) (hx : ((nilpotentHomFunctor (.of R) L).map (r.map p)).hom
      x = 0) : (t D x).1 = (inr (snd (t D x).1) : DualNumber R) := by
    refine TrivSqZeroExt.ext ?_ rfl
    exact (nat p x).symm.trans (congrArg Subtype.val ((congrArg (t _) hx).trans (map_zero (t _))))
  let ψ (l : Module.Dual R L) : R := snd (t D (tangentHom l)).1
  have hψ (l : Module.Dual R L) : (t D (tangentHom l)).1 = (inr (ψ l) : DualNumber R) :=
    ht _ (Subtype.ext (LinearMap.ext fun _ ↦ rfl))
  have hadd (l l' : Module.Dual R L) : ψ (l + l') = ψ l + ψ l' := by
    have h1 : tangentHom (l + l') = tangentHom l + tangentHom l' :=
      Subtype.ext (LinearMap.ext fun x ↦ inr_add R (l x) (l' x))
    have h2 : (t D (tangentHom l + tangentHom l')).1 = (inr (ψ l + ψ l') : DualNumber R) := by
      rw [map_add, ← evalNilpotent_inr F.toFormalGroup, ← hψ, ← hψ]
      rfl
    rw [← h1, hψ] at h2
    exact inr_injective h2
  have hsmul (c : R) (l : Module.Dual R L) : ψ (c • l) = c • ψ l := by
    have h1 : ((nilpotentHomFunctor (.of R) L).map (r.map (σ c))).hom (tangentHom l) =
        tangentHom (c • l) := Subtype.ext (LinearMap.ext fun x ↦ TrivSqZeroExt.map_inr _ _)
    have h2 := nat (σ c) (tangentHom l)
    rw [h1, hψ, hψ] at h2
    exact inr_injective (h2.trans (TrivSqZeroExt.map_inr _ _))
  refine ⟨.ofBijective { toFun := ψ, map_add' := hadd, map_smul' := hsmul }
    ⟨fun l l' hl ↦ ?_, fun c ↦ ?_⟩⟩
  · have h1 : tangentHom l = tangentHom l' := (t D).injective
      (Subtype.ext ((hψ l).trans ((congrArg inr hl).trans (hψ l').symm)))
    exact LinearMap.ext fun x ↦ inr_injective (LinearMap.congr_fun (congrArg Subtype.val h1) x)
  · let x : F.toFormalGroup.NilpotentPoint (DualNumber R) :=
      ⟨inr c, 2, by rw [sq, inr_mul_inr]⟩
    let h := (t D).symm x
    have hx : t D h = x := (t D).apply_symm_apply x
    have h0 : ((nilpotentHomFunctor (.of R) L).map (r.map p)).hom h = 0 := by
      refine (t (.of R R)).injective (Subtype.ext ((nat p h).trans ?_))
      rw [hx]
      exact (congrArg Subtype.val (map_zero (t (.of R R)))).symm
    have hf (y : L) : fst (h.1 y : DualNumber R) = 0 :=
      LinearMap.congr_fun (congrArg Subtype.val h0) y
    let l : Module.Dual R L :=
      { toFun y := snd (h.1 y : DualNumber R)
        map_add' y z := congrArg snd (map_add h.1 y z)
        map_smul' a y :=
          have h1 (z : DualNumber R) : snd (inl a * z) = a • snd z := by simp
          (congrArg snd (map_smul h.1 a y)).trans (h1 (h.1 y)) }
    have hl : tangentHom l = h := Subtype.ext (LinearMap.ext fun y ↦
      (TrivSqZeroExt.ext (hf y).symm rfl : (inr (l y) : DualNumber R) = h.1 y))
    refine ⟨l, inr_injective ((hψ l).symm.trans ?_)⟩
    rw [hl, hx]

/-- If the formal group of an invertible module has a coordinate over the base ring, then the module
is free. -/
theorem free_of_hasCoordinateLaw [Module.Invertible R L] {F : FGL R}
    (h : HasCoordinateLaw (𝟙 (CommRingCat.of R)) (nilpotentHomFunctor (.of R) L) F) :
    Module.Free R L := by
  obtain ⟨e⟩ := nonempty_dual_equiv h
  exact .of_equiv ((Module.Invertible.linearEquiv R L).symm ≪≫ₗ
    TensorProduct.congr e (.refl R L) ≪≫ₗ TensorProduct.lid R L)

end ComplementaryLemmas.Landweber
