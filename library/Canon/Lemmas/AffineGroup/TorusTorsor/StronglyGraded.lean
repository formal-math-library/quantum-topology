import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# Torsors under a split torus as strongly graded algebras

An action of the split torus with character group `Λ` on an affine scheme `Spec A` over `Spec R`
is a grading of the `R`-algebra `A` by `Λ`. When the part of degree zero is `R`, the action is
that of a torsor exactly when the grading is strong: the shear map `a ⊗ b ↦ (a * b_l)_l` is then
bijective, the parts are invertible modules multiplying isomorphically, and `A` is faithfully
flat. Thus a torsor is a multiplicative family of lines indexed by the characters.

* `GradedAlgebra.IsStronglyGraded`: one lies in every product of opposite parts.
* `GradedAlgebra.bijective_lift_mulPart`: the parts multiply isomorphically.
* `GradedAlgebra.invertible_part`: the parts are invertible.
* `GradedAlgebra.bijective_shear_iff`: the shear map is bijective exactly for strong gradings.
* `GradedAlgebra.faithfullyFlat_of_isStronglyGraded`: faithful flatness.
-/

open TensorProduct DirectSum

namespace GradedAlgebra

variable {Λ R A : Type*} [AddCommGroup Λ] [DecidableEq Λ] [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : Λ → Submodule R A) [GradedAlgebra 𝒜]

/-- A grading is strong when one is a sum of products of opposite degrees, in every degree. -/
def IsStronglyGraded : Prop := ∀ l, (1 : A) ∈ 𝒜 l * 𝒜 (-l)

/-- Multiplication of two parts into the part of the sum of their degrees. -/
def mulPart {l m n : Λ} (h : l + m = n) : 𝒜 l →ₗ[R] 𝒜 m →ₗ[R] 𝒜 n :=
  LinearMap.mk₂ R (fun x y => ⟨(x : A) * y, h ▸ SetLike.mul_mem_graded x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

@[simp]
theorem coe_mulPart {l m n : Λ} (h : l + m = n) (x : 𝒜 l) (y : 𝒜 m) :
    (mulPart 𝒜 h x y : A) = x * y := rfl

/-- An element of a product of two parts comes from their tensor product. -/
theorem exists_tensor_of_mem_mul {l m n : Λ} (h : l + m = n) {w : A} (hw : w ∈ 𝒜 l * 𝒜 m) :
    ∃ t : 𝒜 l ⊗[R] 𝒜 m, (lift (mulPart 𝒜 h) t : A) = w := by
  induction hw using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy => exact ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩
  | add x _ y _ hx hy =>
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨u, rfl⟩ := hy
    exact ⟨t + u, by simp⟩

variable {𝒜}

omit [DecidableEq Λ] [GradedAlgebra 𝒜] in
/-- Elements of degree zero are scalars when the part of degree zero is the base. -/
theorem exists_eq_algebraMap (h0 : 𝒜 0 ≤ 1) {x : A} (hx : x ∈ 𝒜 0) :
    ∃ r : R, algebraMap R A r = x :=
  Submodule.mem_one.1 (h0 hx)

/-- In a strong grading over its base the parts multiply isomorphically. -/
theorem bijective_lift_mulPart (hs : IsStronglyGraded 𝒜) (h0 : 𝒜 0 ≤ 1) {l m n : Λ}
    (h : l + m = n) : Function.Bijective (lift (mulPart 𝒜 h)) := by
  obtain ⟨t, ht⟩ := exists_tensor_of_mem_mul 𝒜 (add_neg_cancel m) (hs m)
  let G : 𝒜 m →ₗ[R] 𝒜 (-m) →ₗ[R] 𝒜 n →ₗ[R] 𝒜 l ⊗[R] 𝒜 m :=
    LinearMap.mk₂ R (fun c d =>
      ((TensorProduct.mk R (𝒜 l) (𝒜 m)).flip c).comp
        ((mulPart 𝒜 (show n + -m = l by rw [← h, add_neg_cancel_right])).flip d))
      (fun _ _ _ => by ext z; simp) (fun _ _ _ => by ext z; simp)
      (fun _ _ _ => by ext z; simp) (fun _ _ _ => by ext z; simp [smul_tmul'])
  have right : ∀ (u : 𝒜 m ⊗[R] 𝒜 (-m)) (z : 𝒜 n),
      (lift (mulPart 𝒜 h) (lift G u z) : A) = z * (lift (mulPart 𝒜 (add_neg_cancel m)) u : A) := by
    intro u z
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [G]; ring
    | add u v hu hv => simp [hu, hv, mul_add]
  have left : ∀ (u : 𝒜 m ⊗[R] 𝒜 (-m)) (x : 𝒜 l) (y : 𝒜 m),
      lift G u (mulPart 𝒜 h x y) =
        x ⊗ₜ mulPart 𝒜 (add_zero m) y (lift (mulPart 𝒜 (add_neg_cancel m)) u) := by
    intro u x y
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      obtain ⟨r, hr⟩ := exists_eq_algebraMap h0
        (show (y : A) * d ∈ 𝒜 0 from add_neg_cancel m ▸ SetLike.mul_mem_graded y.2 d.2)
      have hx : mulPart 𝒜 (show n + -m = l by rw [← h, add_neg_cancel_right])
          (mulPart 𝒜 h x y) d = r • x := by
        ext
        simp only [coe_mulPart, Submodule.coe_smul, Algebra.smul_def, hr]
        ring
      have hy : mulPart 𝒜 (add_zero m) y (mulPart 𝒜 (add_neg_cancel m) c d) = r • c := by
        ext
        simp only [coe_mulPart, Submodule.coe_smul, Algebra.smul_def, hr]
        ring
      simp [G, hx, hy]
    | add u v hu hv => simp [hu, hv, tmul_add]
  refine ⟨Function.LeftInverse.injective (g := lift G t) fun u => ?_, fun z => ⟨lift G t z, ?_⟩⟩
  · induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [lift.tmul, left]
      congr
      ext
      simp [ht]
    | add u v hu hv => simp [hu, hv]
  · ext
    rw [right, ht, mul_one]

/-- In a strong grading over its base the parts are invertible. -/
theorem invertible_part (hs : IsStronglyGraded 𝒜) (h0 : 𝒜 0 ≤ 1)
    (hinj : Function.Injective (algebraMap R A)) (l : Λ) : Module.Invertible R (𝒜 l) := by
  let f : R →ₗ[R] 𝒜 0 := (Algebra.linearMap R A).codRestrict (𝒜 0) fun r =>
    SetLike.algebraMap_mem_graded 𝒜 r
  have hf : Function.Bijective f :=
    ⟨fun a b hab => hinj (congrArg Subtype.val hab),
      fun x => (exists_eq_algebraMap h0 x.2).imp fun r hr => Subtype.ext hr⟩
  exact Module.Invertible.left (LinearEquiv.ofBijective _
    (bijective_lift_mulPart hs h0 (add_neg_cancel l)) ≪≫ₗ (LinearEquiv.ofBijective f hf).symm)

variable (𝒜)

/-- The shear map of the action: `a ⊗ b` goes to the products of `a` with the parts of `b`. -/
noncomputable def shear : A ⊗[R] A →ₗ[R] Λ →₀ A :=
  lift <| LinearMap.mk₂ R
    (fun a b => DirectSum.toModule R Λ (Λ →₀ A)
      (fun l => (Finsupp.lsingle l).comp ((LinearMap.mulLeft R a).comp (𝒜 l).subtype))
      (decompose 𝒜 b))
    (fun a a' b => by
      induction b using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | homogeneous b =>
        simp only [decompose_coe, ← lof_eq_of R, toModule_lof]
        simp [add_mul]
      | add b b' hb hb' => simp only [decompose_add, map_add, hb, hb']; abel)
    (fun r a b => by
      induction b using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | homogeneous b =>
        simp only [decompose_coe, ← lof_eq_of R, toModule_lof]
        simp
      | add b b' hb hb' => simp only [decompose_add, map_add, hb, hb', smul_add])
    (fun a b b' => by simp)
    (fun r a b => by simp)

theorem shear_tmul_of_mem (a : A) {l : Λ} {b : A} (hb : b ∈ 𝒜 l) :
    shear 𝒜 (a ⊗ₜ b) = Finsupp.single l (a * b) := by
  simp only [shear, lift.tmul, LinearMap.mk₂_apply, decompose_of_mem 𝒜 hb]
  rw [← lof_eq_of R, toModule_lof]
  rfl

/-- The coefficient of the shear map is multiplication by a part. -/
theorem shear_tmul_apply (a b : A) (l : Λ) :
    shear 𝒜 (a ⊗ₜ b) l = a * decompose 𝒜 b l := by
  induction b using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i b =>
    rw [shear_tmul_of_mem 𝒜 a b.2, decompose_coe]
    by_cases hi : i = l
    · subst hi; simp
    · simp [hi, of_eq_of_ne _ _ _ (Ne.symm hi)]
  | add b b' hb hb' => simp [tmul_add, mul_add, hb, hb']

/-- Surjectivity of the shear map makes a grading strong. -/
theorem isStronglyGraded_of_surjective_shear (h : Function.Surjective (shear 𝒜)) :
    IsStronglyGraded 𝒜 := by
  intro l
  have key : ∀ t : A ⊗[R] A, (decompose 𝒜 (shear 𝒜 t l) 0 : A) ∈ 𝒜 l * 𝒜 (-l) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [shear_tmul_apply,
        show (0 : Λ) = -l + l from (neg_add_cancel l).symm,
        coe_decompose_mul_add_of_right_mem 𝒜 (decompose 𝒜 b l).2, mul_comm]
      exact Submodule.mul_mem_mul (decompose 𝒜 a (-l)).2 (decompose 𝒜 b l).2
    | add t u ht hu =>
      simpa only [map_add, Finsupp.add_apply, decompose_add, DirectSum.add_apply,
        Submodule.coe_add] using add_mem ht hu
  obtain ⟨t, ht⟩ := h (Finsupp.single l 1)
  have := key t
  rwa [ht, Finsupp.single_eq_same, decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)] at this

/-- The shear map of a strong grading over its base is bijective. -/
theorem bijective_shear (hs : IsStronglyGraded 𝒜) (h0 : 𝒜 0 ≤ 1) :
    Function.Bijective (shear 𝒜) := by
  choose t ht using fun l => exists_tensor_of_mem_mul 𝒜 (add_neg_cancel l) (hs l)
  let H : ∀ l : Λ, 𝒜 l →ₗ[R] 𝒜 (-l) →ₗ[R] A →ₗ[R] A ⊗[R] A := fun l =>
    LinearMap.mk₂ R (fun c d => ((TensorProduct.mk R A A).flip (c : A)).comp
        (LinearMap.mulRight R (d : A)))
      (fun _ _ _ => by ext z; simp) (fun _ _ _ => by ext z; simp)
      (fun _ _ _ => by ext z; simp [mul_add])
      (fun _ _ _ => by ext z; simp [smul_tmul'])
  let inv : (Λ →₀ A) →ₗ[R] A ⊗[R] A := Finsupp.lsum R fun l => lift (H l) (t l)
  have right : ∀ (l : Λ) (u : 𝒜 l ⊗[R] 𝒜 (-l)) (a : A),
      shear 𝒜 (lift (H l) u a) =
        Finsupp.single l (a * (lift (mulPart 𝒜 (add_neg_cancel l)) u : A)) := by
    intro l u a
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [H, shear_tmul_of_mem 𝒜 _ c.2, mul_assoc, mul_comm (d : A)]
    | add u v hu hv => simp [hu, hv, mul_add]
  have left : ∀ (l : Λ) (u : 𝒜 l ⊗[R] 𝒜 (-l)) (a : A) (b : 𝒜 l),
      lift (H l) u (a * b) = a ⊗ₜ ((b : A) * (lift (mulPart 𝒜 (add_neg_cancel l)) u : A)) := by
    intro l u a b
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      obtain ⟨r, hr⟩ := exists_eq_algebraMap h0
        (show (b : A) * d ∈ 𝒜 0 from add_neg_cancel l ▸ SetLike.mul_mem_graded b.2 d.2)
      have h1 : a * (b : A) * d = r • a := by rw [mul_assoc, ← hr, Algebra.smul_def, mul_comm]
      have h2 : (b : A) * ((c : A) * d) = r • (c : A) := by rw [Algebra.smul_def, hr]; ring
      simp [H, h1, h2]
    | add u v hu hv => simp [hu, hv, mul_add, tmul_add]
  refine ⟨Function.LeftInverse.injective (g := inv) fun u => ?_, fun f => ⟨inv f, ?_⟩⟩
  · induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction b using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous l b => simp [inv, shear_tmul_of_mem 𝒜 a b.2, left, ht]
      | add b b' hb hb' => simp [tmul_add, hb, hb']
    | add u v hu hv => simp [hu, hv]
  · induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single l a => simp [inv, right, ht]

/-- Over its base, a grading is strong exactly when its shear map is bijective: this is the
condition on a torsor. -/
theorem bijective_shear_iff (h0 : 𝒜 0 ≤ 1) :
    Function.Bijective (shear 𝒜) ↔ IsStronglyGraded 𝒜 :=
  ⟨fun h => isStronglyGraded_of_surjective_shear 𝒜 h.2, fun h => bijective_shear 𝒜 h h0⟩

/-- A strongly graded algebra over its part of degree zero is faithfully flat. -/
theorem faithfullyFlat_of_isStronglyGraded (hs : IsStronglyGraded 𝒜) (h0 : 𝒜 0 ≤ 1)
    (hinj : Function.Injective (algebraMap R A)) : Module.FaithfullyFlat R A := by
  have : ∀ l, Module.Invertible R (𝒜 l) := invertible_part hs h0 hinj
  have hflat : Module.Flat R A := Module.Flat.of_linearEquiv (decomposeLinearEquiv 𝒜)
  refine ⟨fun m hm htop => hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)⟩
  have h1 : (1 : A) ∈ (m • ⊤ : Submodule R A) := htop.ge Submodule.mem_top
  have key : ∀ x ∈ (m • ⊤ : Submodule R A), ∃ r ∈ m, algebraMap R A r = decompose 𝒜 x 0 := by
    intro x hx
    induction hx using Submodule.smul_induction_on' with
    | smul r hr a _ =>
      obtain ⟨s, hs'⟩ := exists_eq_algebraMap h0 (decompose 𝒜 a 0).2
      refine ⟨r * s, m.mul_mem_right s hr, ?_⟩
      rw [map_mul, hs', ← Algebra.smul_def, decompose_smul, DirectSum.smul_apply,
        Submodule.coe_smul]
    | add x _ y _ hx hy =>
      obtain ⟨r, hr, hr'⟩ := hx
      obtain ⟨s, hs₀, hs'⟩ := hy
      exact ⟨r + s, m.add_mem hr hs₀, by simp [hr', hs']⟩
  obtain ⟨r, hr, hr'⟩ := key 1 h1
  rw [decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜), ← map_one (algebraMap R A)] at hr'
  exact hinj hr' ▸ hr

end GradedAlgebra
