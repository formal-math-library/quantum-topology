/-
Unitary theories of surfaces with an auxiliary structure.
-/
import Canon.Bordism.UnitaryTQFT3

/-!
# Unitary theories of surfaces with an auxiliary structure

Many theories with a framing anomaly need a further structure on every surface, such as a
Lagrangian subspace of its homology or a `p₁`-structure.  Up to phases the structure does not
matter: after a choice of one structure on every surface such a theory is a
`BordismB.UnitaryTQFT3` with the same spaces and the same moduli of the numbers of closed
manifolds.

## Main definitions and results

* `BordismB.StructuredTQFT3`: unitary theories of surfaces with an auxiliary structure.
* `BordismB.StructuredTQFT3.exists_unitaryTQFT3`: each of them gives a theory of surfaces alone.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

universe u

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- A **projective unitary (2+1)-dimensional topological quantum field theory of surfaces with an
auxiliary structure**.  Every surface has structures `Str M`; they have disjoint unions and
opposites.  The theory gives a Hilbert space to every surface with a structure, a vector to every
3-manifold and structure on its boundary, and a unitary map to every orientation-preserving
diffeomorphism between surfaces with any two structures, the map of its mapping cylinder with
these structures at the two ends.  The laws are those of `BordismB.UnitaryTQFT3`, each up to a
phase. -/
structure StructuredTQFT3 where
  /-- The auxiliary structures on a surface. -/
  Str : ClosedOrientedManifold 2 → Type u
  /-- Every surface has a structure. -/
  nonempty_str : ∀ M, Nonempty (Str M)
  /-- The structure of the empty surface. -/
  emptyStr : Str (empty 2)
  /-- The disjoint union of two structures. -/
  sumStr : ∀ {M N : ClosedOrientedManifold 2}, Str M → Str N → Str (M.sum N)
  /-- The structure on the surface with the opposite orientation. -/
  reverseStr : ∀ {M : ClosedOrientedManifold 2}, Str M → Str M.reverse
  /-- The Hilbert space of a surface with a structure. -/
  H : ∀ {M : ClosedOrientedManifold 2}, Str M → Type
  [normedAddCommGroup : ∀ {M} (a : Str M), NormedAddCommGroup (H a)]
  [innerProductSpace : ∀ {M} (a : Str M), InnerProductSpace ℂ (H a)]
  [finiteDimensional : ∀ {M} (a : Str M), FiniteDimensional ℂ (H a)]
  /-- The space of the empty surface is `ℂ`. -/
  unit : H emptyStr ≃ₗᵢ[ℂ] ℂ
  /-- The vector of a 3-manifold whose boundary has a structure. -/
  vec : ∀ {M : ClosedOrientedManifold 2} (a : Str M), Hom (empty 2) M → H a
  /-- The unitary map of an orientation-preserving diffeomorphism. -/
  U : ∀ {M N : ClosedOrientedManifold 2} (a : Str M) (b : Str N) (f : SurfaceDiffeo M N),
    M.orientation.Preserves N.orientation f → (H a ≃ₗᵢ[ℂ] H b)
  /-- The space of a disjoint union is the tensor product of the spaces. -/
  tensor : ∀ {M N : ClosedOrientedManifold 2} (a : Str M) (b : Str N),
    H a ⊗[ℂ] H b ≃ₗ[ℂ] H (sumStr a b)
  /-- The space of the surface with the opposite orientation is the conjugate space. -/
  conj : ∀ {M : ClosedOrientedManifold 2} (a : Str M), H a ≃ₗᵢ⋆[ℂ] H (reverseStr a)
  /-- The identification of a disjoint union is one of Hilbert spaces. -/
  inner_tensor : ∀ {M N : ClosedOrientedManifold 2} (a : Str M) (b : Str N) (x x' : H a)
    (y y' : H b), inner ℂ (tensor a b (x ⊗ₜ[ℂ] y)) (tensor a b (x' ⊗ₜ[ℂ] y')) =
      inner ℂ x x' * inner ℂ y y'
  /-- `U (g ∘ f) = U g ∘ U f`. -/
  U_trans : ∀ {M N P : ClosedOrientedManifold 2} (a : Str M) (b : Str N) (c : Str P)
    (f : SurfaceDiffeo M N) (hf : M.orientation.Preserves N.orientation f)
    (g : SurfaceDiffeo N P) (hg : N.orientation.Preserves P.orientation g),
    EqUpToPhase (fun x => U a c (f.trans g) (preserves_trans hf hg) x)
      (fun x => U b c g hg (U a b f hf x))
  /-- The identifications of disjoint unions are natural. -/
  U_sumCongr : ∀ {M N M' N' : ClosedOrientedManifold 2} (a : Str M) (b : Str N) (a' : Str M')
    (b' : Str N') (f : SurfaceDiffeo M N) (hf : M.orientation.Preserves N.orientation f)
    (g : SurfaceDiffeo M' N') (hg : M'.orientation.Preserves N'.orientation g),
    EqUpToPhase
      (fun p : H a × H a' => U (sumStr a a') (sumStr b b') (sumCongr f g)
        (preserves_sumCongr hf hg) (tensor a a' (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : H a × H a' => tensor b b' (U a b f hf p.1 ⊗ₜ[ℂ] U a' b' g hg p.2))
  /-- The identifications do not depend on the order of two parts. -/
  U_sumComm : ∀ {M N : ClosedOrientedManifold 2} (a : Str M) (b : Str N),
    EqUpToPhase
      (fun p : H a × H b => U (sumStr a b) (sumStr b a) (sumComm M N) (preserves_sumComm M N)
        (tensor a b (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : H a × H b => tensor b a (p.2 ⊗ₜ[ℂ] p.1))
  /-- The identifications do not depend on the grouping of three parts. -/
  U_sumAssoc : ∀ {M N P : ClosedOrientedManifold 2} (a : Str M) (b : Str N) (c : Str P),
    EqUpToPhase
      (fun p : H a × H b × H c => U (sumStr (sumStr a b) c) (sumStr a (sumStr b c))
        (sumAssoc M N P) (preserves_sumAssoc M N P)
        (tensor (sumStr a b) c (tensor a b (p.1 ⊗ₜ[ℂ] p.2.1) ⊗ₜ[ℂ] p.2.2)))
      (fun p : H a × H b × H c =>
        tensor a (sumStr b c) (p.1 ⊗ₜ[ℂ] tensor b c (p.2.1 ⊗ₜ[ℂ] p.2.2)))
  /-- An empty part multiplies by its number. -/
  U_sumEmpty : ∀ {M : ClosedOrientedManifold 2} (a : Str M),
    EqUpToPhase
      (fun p : H a × H emptyStr => U (sumStr a emptyStr) a (sumEmpty M) (preserves_sumEmpty M)
        (tensor a emptyStr (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : H a × H emptyStr => unit p.2 • p.1)
  /-- Conjugation is natural. -/
  conj_U : ∀ {M N : ClosedOrientedManifold 2} (a : Str M) (b : Str N) (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f),
    EqUpToPhase (fun x => conj b (U a b f hf x))
      (fun x => U (M := M.reverse) (N := N.reverse) (reverseStr a) (reverseStr b) f
        (preserves_reverse hf) (conj a x))
  /-- Conjugating twice is the identity. -/
  conj_conj : ∀ {M : ClosedOrientedManifold 2} (a : Str M),
    EqUpToPhase (fun x => conj (reverseStr a) (conj a x))
      (fun x => U (M := M) (N := M.reverse.reverse) a (reverseStr (reverseStr a))
        (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl_reverse_reverse M) x)
  /-- The conjugate of a disjoint union is the tensor product of the conjugates. -/
  conj_tensor : ∀ {M N : ClosedOrientedManifold 2} (a : Str M) (b : Str N),
    EqUpToPhase
      (fun p : H a × H b => conj (sumStr a b) (tensor a b (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : H a × H b => U (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (sumStr (reverseStr a) (reverseStr b)) (reverseStr (sumStr a b))
        (Diffeomorph.refl (𝓡 2) (M.carrier ⊕ N.carrier) ∞) (preserves_refl_reverse_sum M N)
        (tensor (reverseStr a) (reverseStr b) (conj a p.1 ⊗ₜ[ℂ] conj b p.2)))
  /-- A diffeomorphism of 3-manifolds which restricts to `f` on the boundaries makes `U f` carry
  one vector to the other. -/
  U_vec : ∀ {M N : ClosedOrientedManifold 2} (a : Str M) (b : Str N) (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) (S₁ : BordismB (empty 2) M)
    (S₂ : BordismB (empty 2) N) (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ S₂.carrier),
    S₁.orientation.Preserves S₂.orientation ψ →
    (∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, f x)) →
    EqUpToPhase (U a b f hf (vec a (Hom.mk S₁))) (vec b (Hom.mk S₂))
  /-- The number of the empty 3-manifold is `1`. -/
  vec_empty : EqUpToPhase (unit (vec emptyStr (Hom.id (empty 2)))) 1
  /-- The vector of a disjoint union is the tensor product of the vectors. -/
  vec_sum : ∀ {M N : ClosedOrientedManifold 2} (a : Str M) (b : Str N) (s : Hom (empty 2) M)
    (t : Hom (empty 2) N),
    EqUpToPhase
      (vec (sumStr a b) (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((s : 𝟙_ (ClosedOrientedManifold 2) ⟶ M) ⊗ₘ (t : 𝟙_ (ClosedOrientedManifold 2) ⟶ N))))
      (tensor a b (vec a s ⊗ₜ[ℂ] vec b t))
  /-- Reversing the orientation conjugates the vector. -/
  vec_opposite : ∀ {M : ClosedOrientedManifold 2} (a : Str M) (s : Hom (empty 2) M),
    EqUpToPhase (vec (reverseStr a) s.opposite) (conj a (vec a s))
  /-- The number of a closed manifold cut into two along a surface is the inner product of the
  vectors of the two parts. -/
  vec_glue : ∀ {M : ClosedOrientedManifold 2} (a : Str M) (s₁ s₂ : Hom (empty 2) M),
    EqUpToPhase (unit (vec emptyStr (s₁.comp s₂.reverse))) (inner ℂ (vec a s₂) (vec a s₁))
  /-- The cylinder induces the identity map. -/
  vec_cylinder : ∀ {M : ClosedOrientedManifold 2} (a : Str M),
    EqUpToPhase
      (fun p : H a × H a => inner ℂ (tensor a (reverseStr a) (p.1 ⊗ₜ[ℂ] conj a p.2))
        (vec (sumStr a (reverseStr a)) (Hom.mk (cylinder M).bendIn)))
      (fun p : H a × H a => inner ℂ p.1 p.2)
  /-- Gluing along a part of the boundaries contracts the vectors. -/
  vec_glueAlong : ∀ {M₁ M₂ M₃ : ClosedOrientedManifold 2} (a₁ : Str M₁) (a₂ : Str M₂)
    (a₃ : Str M₃) (s₁ : Hom (empty 2) (M₁.sum M₃)) (s₂ : Hom (empty 2) (M₂.sum M₃.reverse)),
    EqUpToPhase (vec (sumStr a₁ a₂) (s₁.glueAlong s₂)) (tensor a₁ a₂ (tensorContract
      ((innerₛₗ ℂ).comp (conj a₃).toLinearEquiv.toLinearMap)
      ((tensor a₁ a₃).symm (vec (sumStr a₁ a₃) s₁) ⊗ₜ[ℂ]
        (tensor a₂ (reverseStr a₃)).symm (vec (sumStr a₂ (reverseStr a₃)) s₂))))

/-! ### Vectors up to phases -/

namespace EqUpToPhase

variable {ι κ V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Agreement up to a phase is symmetric. -/
theorem symm {x y : V} (h : EqUpToPhase x y) : EqUpToPhase y x := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, by rw [norm_inv, hc, inv_one],
    (inv_smul_smul₀ (norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)) y).symm⟩

/-- Agreement up to a phase is transitive. -/
theorem trans {x y z : V} (h : EqUpToPhase x y) (h' : EqUpToPhase y z) : EqUpToPhase x z := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c * c', by rw [norm_mul, hc, hc', one_mul], smul_smul c c' z⟩

/-- Vectors which agree up to a phase do so after a linear map. -/
theorem map {x y : V} (h : EqUpToPhase x y) (f : V →ₗ[ℂ] W) : EqUpToPhase (f x) (f y) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, map_smul f c y⟩

/-- Families which agree up to a phase do so after a linear map. -/
theorem compLeft {x y : ι → V} (h : EqUpToPhase x y) (f : V →ₗ[ℂ] W) :
    EqUpToPhase (fun i => f (x i)) fun i => f (y i) :=
  h.map (f.compLeft ι)

/-- Families which agree up to a phase do so after reindexing. -/
theorem comp {x y : ι → V} (h : EqUpToPhase x y) (g : κ → ι) :
    EqUpToPhase (fun j => x (g j)) fun j => y (g j) :=
  h.map (LinearMap.funLeft ℂ V g)

/-- Inner products of vectors which agree up to phases agree up to a phase. -/
theorem inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x x' : ι → E}
    {y y' : E} (h : EqUpToPhase x x') (h' : EqUpToPhase y y') :
    EqUpToPhase (fun i => Inner.inner ℂ (x i) y) fun i => Inner.inner ℂ (x' i) y' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨starRingEnd ℂ c * c', by rw [norm_mul, RCLike.norm_conj, hc, hc', one_mul],
    funext fun i => by
      simp only [Pi.smul_apply, inner_smul_left, inner_smul_right, smul_eq_mul]
      ring⟩

/-- Tensor products of vectors which agree up to phases agree up to a phase. -/
theorem tmul {x x' : V} {y y' : W} (h : EqUpToPhase x x') (h' : EqUpToPhase y y') :
    EqUpToPhase (x ⊗ₜ[ℂ] y) (x' ⊗ₜ[ℂ] y') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c * c', by rw [norm_mul, hc, hc', one_mul], TensorProduct.smul_tmul_smul c c' x' y'⟩

end EqUpToPhase

/-- A contraction is natural in its last factor. -/
theorem tensorContract_tmul_map {A B C D D' : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup D'] [Module ℂ D'] {b : C →ₗ[ℂ] D →ₗ[ℂ] ℂ} {b' : C →ₗ[ℂ] D' →ₗ[ℂ] ℂ}
    {g : D →ₗ[ℂ] D'} (h : ∀ z w, b' z (g w) = b z w) (x : A ⊗[ℂ] C) (y : B ⊗[ℂ] D) :
    tensorContract b' (x ⊗ₜ[ℂ] TensorProduct.map LinearMap.id g y) =
      tensorContract b (x ⊗ₜ[ℂ] y) := by
  induction x with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add x x' hx hx' =>
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, hx, hx']
  | tmul a c =>
    induction y with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add y y' hy hy' =>
      rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, hy, hy']
    | tmul e d => simp [tensorContract, h]

namespace StructuredTQFT3

variable (Z : StructuredTQFT3.{u}) {M N P : ClosedOrientedManifold 2}

instance (a : Z.Str M) : NormedAddCommGroup (Z.H a) := Z.normedAddCommGroup a

instance (a : Z.Str M) : InnerProductSpace ℂ (Z.H a) := Z.innerProductSpace a

instance (a : Z.Str M) : FiniteDimensional ℂ (Z.H a) := Z.finiteDimensional a

/-- The **number of a closed oriented 3-manifold**. -/
def closedValue (M : ClosedOrientedManifold 3) : ℂ :=
  Z.unit (Z.vec Z.emptyStr (Hom.mk (BordismB.ofClosed (M := empty 2) (N := empty 2)
    (Manifold.OverHalfSpace 3 M.carrier) (Manifold.OverHalfSpace.orientation 3 M.orientation))))

/-- The change of the structure on a surface. -/
def change (a b : Z.Str M) : Z.H a ≃ₗᵢ[ℂ] Z.H b :=
  Z.U a b (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M)

/-- The map of a diffeomorphism absorbs a change of structure before it. -/
theorem U_change (a a' : Z.Str M) (b : Z.Str N) (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) :
    EqUpToPhase (fun x => Z.U a' b f hf (Z.change a a' x)) fun x => Z.U a b f hf x :=
  (Z.U_trans a a' b _ (preserves_refl M) f hf).symm

/-- The map of a diffeomorphism absorbs a change of structure after it. -/
theorem change_U (a : Z.Str M) (b b' : Z.Str N) (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) :
    EqUpToPhase (fun x => Z.change b b' (Z.U a b f hf x)) fun x => Z.U a b' f hf x :=
  (Z.U_trans a b b' f hf _ (preserves_refl N)).symm

/-- No change of structure is the identity. -/
theorem change_self (a : Z.Str M) : EqUpToPhase (fun x => Z.change a a x) fun x => x := by
  have h := (Z.U_change a a a _ (preserves_refl M)).compLeft
    (Z.change a a).symm.toLinearEquiv.toLinearMap
  refine EqUpToPhase.trans ?_ (h.trans ?_)
  · exact ⟨1, norm_one, funext fun x =>
      ((Z.change a a).symm_apply_apply (Z.change a a x)).symm.trans (one_smul ℂ _).symm⟩
  · exact ⟨1, norm_one, funext fun x =>
      ((Z.change a a).symm_apply_apply x).trans (one_smul ℂ _).symm⟩

/-- A change of structure carries one vector of a 3-manifold to the other. -/
theorem change_vec (a b : Z.Str M) (s : Hom (empty 2) M) :
    EqUpToPhase (Z.change a b (Z.vec a s)) (Z.vec b s) := by
  obtain ⟨S, rfl⟩ := Hom.exists_rep s
  exact Z.U_vec a b _ _ S S (Diffeomorph.refl (𝓡∂ (2 + 1)) S.carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) fun _ => rfl

/-- The same for the inverse of a change of structure. -/
theorem change_symm_vec (a b : Z.Str M) (s : Hom (empty 2) M) :
    EqUpToPhase ((Z.change a b).symm (Z.vec b s)) (Z.vec a s) :=
  ((Z.change_vec a b s).symm.map (Z.change a b).symm.toLinearEquiv.toLinearMap).trans
    ⟨1, norm_one, ((Z.change a b).symm_apply_apply (Z.vec a s)).trans (one_smul ℂ _).symm⟩

/-- The identifications of disjoint unions are natural in changes of structure. -/
theorem tensor_change (a b : Z.Str M) (a' b' : Z.Str N) :
    EqUpToPhase
      (fun z => Z.tensor b b' (TensorProduct.map (Z.change a b).toLinearEquiv.toLinearMap
        (Z.change a' b').toLinearEquiv.toLinearMap z))
      fun z => Z.change (Z.sumStr a a') (Z.sumStr b b') (Z.tensor a a' z) := by
  obtain ⟨c, hc, h⟩ := Z.U_sumCongr a b a' b' (Diffeomorph.refl (𝓡 2) M.carrier ∞)
    (preserves_refl M) (Diffeomorph.refl (𝓡 2) N.carrier ∞) (preserves_refl N)
  have hU : Z.U (Z.sumStr a a') (Z.sumStr b b') (sumCongr (Diffeomorph.refl (𝓡 2) M.carrier ∞)
      (Diffeomorph.refl (𝓡 2) N.carrier ∞)) (preserves_sumCongr (preserves_refl M)
        (preserves_refl N)) = Z.change (Z.sumStr a a') (Z.sumStr b b') := by
    have e : sumCongr (Diffeomorph.refl (𝓡 2) M.carrier ∞) (Diffeomorph.refl (𝓡 2) N.carrier ∞) =
        Diffeomorph.refl (𝓡 2) (M.sum N).carrier ∞ :=
      Diffeomorph.ext fun x => by rcases x with x | x <;> rfl
    unfold change
    congr 1
  have key : (Z.change (Z.sumStr a a') (Z.sumStr b b')).toLinearEquiv.toLinearMap ∘ₗ
      (Z.tensor a a').toLinearMap = c • ((Z.tensor b b').toLinearMap ∘ₗ
        TensorProduct.map (Z.change a b).toLinearEquiv.toLinearMap
          (Z.change a' b').toLinearEquiv.toLinearMap) :=
    TensorProduct.ext' fun x y => (congrArg (fun u => u (Z.tensor a a' (x ⊗ₜ y))) hU).symm.trans
      (congrFun h (x, y))
  exact EqUpToPhase.symm ⟨c, hc, funext fun z => LinearMap.congr_fun key z⟩

/-- The identifications of disjoint unions are natural in a change of the first structure. -/
theorem tensor_change_left (a b : Z.Str M) (c : Z.Str N) :
    EqUpToPhase
      (fun z => Z.tensor b c
        (TensorProduct.map (Z.change a b).toLinearEquiv.toLinearMap LinearMap.id z))
      fun z => Z.change (Z.sumStr a c) (Z.sumStr b c) (Z.tensor a c z) := by
  obtain ⟨r, hr, h⟩ := Z.change_self c
  have h' : (Z.change c c).toLinearEquiv.toLinearMap = r • LinearMap.id :=
    LinearMap.ext (congrFun h)
  have key := Z.tensor_change a b c c
  simp only [h', TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul] at key
  exact EqUpToPhase.trans (EqUpToPhase.symm ⟨r, hr, rfl⟩) key

/-- The identifications of disjoint unions are natural in a change of the second structure. -/
theorem tensor_change_right (a : Z.Str M) (b c : Z.Str N) :
    EqUpToPhase
      (fun z => Z.tensor a c
        (TensorProduct.map LinearMap.id (Z.change b c).toLinearEquiv.toLinearMap z))
      fun z => Z.change (Z.sumStr a b) (Z.sumStr a c) (Z.tensor a b z) := by
  obtain ⟨r, hr, h⟩ := Z.change_self a
  have h' : (Z.change a a).toLinearEquiv.toLinearMap = r • LinearMap.id :=
    LinearMap.ext (congrFun h)
  have key := Z.tensor_change a a b c
  simp only [h', TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul] at key
  exact EqUpToPhase.trans (EqUpToPhase.symm ⟨r, hr, rfl⟩) key

/-- The theory on surfaces alone that a choice `σ` of structures gives. -/
def ofChoice (σ : ∀ M, Z.Str M) : UnitaryTQFT3 where
  H M := Z.H (σ M)
  unit := (Z.change (σ (empty 2)) Z.emptyStr).trans Z.unit
  vec s := Z.vec (σ _) s
  U f hf := Z.U (σ _) (σ _) f hf
  tensor M N := (Z.tensor (σ M) (σ N)).trans
    (Z.change (Z.sumStr (σ M) (σ N)) (σ (M.sum N))).toLinearEquiv
  conj M := (Z.conj (σ M)).trans (Z.change (Z.reverseStr (σ M)) (σ M.reverse))
  inner_tensor M N x x' y y' := by
    refine (LinearIsometryEquiv.inner_map_map _ _ _).trans (Z.inner_tensor _ _ x x' y y')
  U_trans f hf g hg := Z.U_trans _ _ _ f hf g hg
  U_sumCongr {M N M' N'} f hf g hg := by
    let t : Z.H (σ M) × Z.H (σ M') → Z.H (Z.sumStr (σ M) (σ M')) := fun p =>
      Z.tensor _ _ (p.1 ⊗ₜ p.2)
    exact ((Z.U_change _ _ _ _ (preserves_sumCongr hf hg)).comp t).trans
      (((Z.change_U _ (Z.sumStr (σ N) (σ N')) _ _ (preserves_sumCongr hf hg)).comp t).symm.trans
        ((Z.U_sumCongr _ (σ N) _ (σ N') f hf g hg).compLeft
          (Z.change _ (σ (N.sum N'))).toLinearEquiv.toLinearMap))
  U_sumComm M N := by
    let t : Z.H (σ M) × Z.H (σ N) → Z.H (Z.sumStr (σ M) (σ N)) := fun p =>
      Z.tensor _ _ (p.1 ⊗ₜ p.2)
    exact ((Z.U_change _ _ _ _ (preserves_sumComm M N)).comp t).trans
      (((Z.change_U _ (Z.sumStr (σ N) (σ M)) _ _ (preserves_sumComm M N)).comp t).symm.trans
        ((Z.U_sumComm _ _).compLeft (Z.change _ (σ (N.sum M))).toLinearEquiv.toLinearMap))
  U_sumAssoc M N P := by
    let t : Z.H (σ M) × Z.H (σ N) × Z.H (σ P) → Z.H (Z.sumStr (Z.sumStr (σ M) (σ N)) (σ P)) :=
      fun p => Z.tensor _ _ (Z.tensor _ _ (p.1 ⊗ₜ p.2.1) ⊗ₜ p.2.2)
    let t' : Z.H (σ M) × Z.H (σ N) × Z.H (σ P) → Z.H (Z.sumStr (σ M) (Z.sumStr (σ N) (σ P))) :=
      fun p => Z.tensor _ _ (p.1 ⊗ₜ Z.tensor _ _ (p.2.1 ⊗ₜ p.2.2))
    have h₁ := ((Z.tensor_change_left (Z.sumStr (σ M) (σ N)) (σ (M.sum N)) (σ P)).comp
      fun p : Z.H (σ M) × Z.H (σ N) × Z.H (σ P) => Z.tensor _ _ (p.1 ⊗ₜ p.2.1) ⊗ₜ[ℂ] p.2.2).compLeft
        (Z.U _ (σ (M.sum (N.sum P))) (sumAssoc M N P)
          (preserves_sumAssoc M N P)).toLinearEquiv.toLinearMap
    have h₂ := ((Z.tensor_change_right (σ M) (Z.sumStr (σ N) (σ P)) (σ (N.sum P))).comp
      fun p : Z.H (σ M) × Z.H (σ N) × Z.H (σ P) => p.1 ⊗ₜ[ℂ] Z.tensor _ _ (p.2.1 ⊗ₜ p.2.2)).compLeft
        (Z.change _ (σ (M.sum (N.sum P)))).toLinearEquiv.toLinearMap
    have h₃ := (Z.U_sumAssoc (σ M) (σ N) (σ P)).compLeft
      (Z.change _ (σ (M.sum (N.sum P)))).toLinearEquiv.toLinearMap
    refine ((Z.U_change _ _ _ _ (preserves_sumAssoc M N P)).comp _).trans (h₁.trans
      (((Z.U_change _ _ _ _ (preserves_sumAssoc M N P)).comp t).trans ?_))
    exact ((Z.change_U _ _ _ _ (preserves_sumAssoc M N P)).comp t).symm.trans
      (h₃.trans (h₂.trans ((Z.change_U _ _ _ _ (preserves_refl _)).comp t')).symm)
  U_sumEmpty M := by
    let t : Z.H (σ M) × Z.H (σ (empty 2)) → Z.H (Z.sumStr (σ M) (σ (empty 2))) :=
      fun p => Z.tensor _ _ (p.1 ⊗ₜ p.2)
    have h₁ := ((Z.tensor_change_right (σ M) (σ (empty 2)) Z.emptyStr).comp
      fun p : Z.H (σ M) × Z.H (σ (empty 2)) => p.1 ⊗ₜ[ℂ] p.2).compLeft
      (Z.U _ (σ M) (sumEmpty M) (preserves_sumEmpty M)).toLinearEquiv.toLinearMap
    exact ((Z.U_change _ _ _ _ (preserves_sumEmpty M)).comp t).trans
      (((Z.U_change _ _ _ _ (preserves_sumEmpty M)).comp t).symm.trans
        (h₁.symm.trans ((Z.U_sumEmpty (σ M)).comp fun p : Z.H (σ M) × Z.H (σ (empty 2)) =>
          (p.1, Z.change _ _ p.2))))
  conj_U {M N} f hf :=
    ((Z.conj_U (σ M) (σ N) f hf).compLeft
      (Z.change _ (σ N.reverse)).toLinearEquiv.toLinearMap).trans
      (((Z.change_U (M := M.reverse) (N := N.reverse) _ _ _ f (preserves_reverse hf)).comp
        (Z.conj (σ M))).trans
      ((Z.U_change (M := M.reverse) (N := N.reverse) _ _ _ f (preserves_reverse hf)).comp
        (Z.conj (σ M))).symm)
  conj_conj M := by
    have h₁ := ((Z.conj_U (Z.reverseStr (σ M)) (σ M.reverse) _ (preserves_refl _)).comp
      (Z.conj (σ M))).compLeft (Z.change _ (σ M.reverse.reverse)).toLinearEquiv.toLinearMap
    have h₂ := (Z.conj_conj (σ M)).compLeft
      (Z.change _ (σ M.reverse.reverse)).toLinearEquiv.toLinearMap
    exact h₁.trans (((Z.change_U (M := M.reverse.reverse) (N := M.reverse.reverse) _ _ _ _
      (preserves_refl _)).comp fun x => Z.conj _ (Z.conj (σ M) x)).trans (h₂.trans
        (Z.change_U (M := M) (N := M.reverse.reverse) _ _ _ _
          (preserves_refl_reverse_reverse M))))
  conj_tensor M N := by
    let t : Z.H (σ M) × Z.H (σ N) → Z.H (Z.sumStr (Z.reverseStr (σ M)) (Z.reverseStr (σ N))) :=
      fun p => Z.tensor _ _ (Z.conj _ p.1 ⊗ₜ Z.conj _ p.2)
    have h₁ := ((Z.conj_U (Z.sumStr (σ M) (σ N)) (σ (M.sum N)) _ (preserves_refl _)).comp
      fun p : Z.H (σ M) × Z.H (σ N) => Z.tensor _ _ (p.1 ⊗ₜ p.2)).compLeft
        (Z.change _ (σ (M.sum N).reverse)).toLinearEquiv.toLinearMap
    have h₂ := (Z.conj_tensor (σ M) (σ N)).compLeft
      (Z.change _ (σ (M.sum N).reverse)).toLinearEquiv.toLinearMap
    have h₃ := ((Z.tensor_change (Z.reverseStr (σ M)) (σ M.reverse) (Z.reverseStr (σ N))
      (σ N.reverse)).comp fun p : Z.H (σ M) × Z.H (σ N) => Z.conj _ p.1 ⊗ₜ[ℂ] Z.conj _ p.2).compLeft
        (Z.U (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse) _ (σ (M.sum N).reverse) _
            (preserves_refl_reverse_sum M N)).toLinearEquiv.toLinearMap
    refine h₁.trans (((Z.change_U (M := (M.sum N).reverse) (N := (M.sum N).reverse) _ _ _ _
      (preserves_refl _)).comp fun p : Z.H (σ M) × Z.H (σ N) =>
        Z.conj _ (Z.tensor _ _ (p.1 ⊗ₜ p.2))).trans (h₂.trans ?_))
    refine ((Z.change_U (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse) _ _ _ _
      (preserves_refl_reverse_sum M N)).comp t).trans ?_
    refine EqUpToPhase.symm (((Z.U_change (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
      _ _ _ _ (preserves_refl_reverse_sum M N)).comp _).trans (h₃.trans
        ((Z.U_change (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse) _ _ _ _
          (preserves_refl_reverse_sum M N)).comp t)))
  U_vec f hf S₁ S₂ ψ hψ h := Z.U_vec _ _ f hf S₁ S₂ ψ hψ h
  vec_empty := ((Z.change_vec _ _ _).map Z.unit.toLinearEquiv.toLinearMap).trans Z.vec_empty
  vec_sum s t := (Z.change_vec _ _ _).symm.trans
    ((Z.vec_sum _ _ s t).map (Z.change _ _).toLinearEquiv.toLinearMap)
  vec_opposite {M} s := (Z.change_vec (M := M.reverse) _ _ _).symm.trans
    ((Z.vec_opposite (σ M) s).map (Z.change _ _).toLinearEquiv.toLinearMap)
  vec_glue s₁ s₂ := ((Z.change_vec _ _ _).map Z.unit.toLinearEquiv.toLinearMap).trans
    (Z.vec_glue _ s₁ s₂)
  vec_cylinder M := by
    let t : Z.H (σ M) × Z.H (σ M) → Z.H (Z.sumStr (σ M) (Z.reverseStr (σ M))) :=
      fun p => Z.tensor _ _ (p.1 ⊗ₜ Z.conj _ p.2)
    have h₁ := ((Z.tensor_change_right (σ M) (Z.reverseStr (σ M)) (σ M.reverse)).comp
      fun p : Z.H (σ M) × Z.H (σ M) => p.1 ⊗ₜ[ℂ] Z.conj _ p.2).compLeft
        (Z.change _ (σ (M.sum M.reverse))).toLinearEquiv.toLinearMap
    have h₂ := h₁.trans ((Z.change_U _ _ _ _ (preserves_refl _)).comp t)
    refine (h₂.inner (Z.change_vec (Z.sumStr (σ M) (Z.reverseStr (σ M))) _ _).symm).trans
      (EqUpToPhase.trans ?_ (Z.vec_cylinder (σ M)))
    exact ⟨1, norm_one, funext fun p => (LinearIsometryEquiv.inner_map_map _ _ _).trans
      (one_smul ℂ _).symm⟩
  vec_glueAlong {M₁ M₂ M₃} s₁ s₂ := by
    have h₁ := (Z.change_symm_vec (Z.sumStr (σ M₁) (σ M₃)) (σ (M₁.sum M₃)) s₁).map
      (Z.tensor _ _).symm.toLinearMap
    have h₂ := (Z.change_symm_vec (Z.sumStr (σ M₂) (σ M₃.reverse)) (σ (M₂.sum M₃.reverse)) s₂).map
      (Z.tensor _ _).symm.toLinearMap
    have h₃ := (Z.tensor_change_right (σ M₂) (Z.reverseStr (σ M₃)) (σ M₃.reverse)).map
      (LinearMap.proj ((Z.tensor (σ M₂) (Z.reverseStr (σ M₃))).symm (Z.vec _ s₂)))
    simp only [LinearMap.proj_apply, LinearEquiv.apply_symm_apply] at h₃
    have h₄ := (h₃.trans (Z.change_vec _ _ s₂)).symm.map
      (Z.tensor (σ M₂) (σ M₃.reverse)).symm.toLinearMap
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₄
    have h₅ := ((h₁.tmul (h₂.trans h₄)).map (tensorContract ((innerₛₗ ℂ).comp
      ((Z.conj (σ M₃)).trans (Z.change _ (σ M₃.reverse))).toLinearEquiv.toLinearMap)))
    rw [tensorContract_tmul_map (b := (innerₛₗ ℂ).comp (Z.conj (σ M₃)).toLinearEquiv.toLinearMap)
      fun z w => LinearIsometryEquiv.inner_map_map _ _ _] at h₅
    exact (Z.change_vec _ _ _).symm.trans (((Z.vec_glueAlong (σ M₁) (σ M₂) (σ M₃) s₁ s₂).trans
      (h₅.symm.map (Z.tensor _ _).toLinearMap)).map (Z.change _ _).toLinearEquiv.toLinearMap)

/-- **Surfaces with an auxiliary structure.**  A unitary theory of surfaces with an auxiliary
structure gives one of surfaces alone, with the same spaces, dimension for dimension, and the same
moduli of the numbers of closed manifolds. -/
theorem exists_unitaryTQFT3 : ∃ T : UnitaryTQFT3,
    (∀ (M : ClosedOrientedManifold 2) (a : Z.Str M), Nonempty (T.H M ≃ₗᵢ[ℂ] Z.H a)) ∧
      ∀ M : ClosedOrientedManifold 3, EqUpToPhase (T.closedValue M) (Z.closedValue M) := by
  let σ : ∀ M, Z.Str M := fun M => (Z.nonempty_str M).some
  exact ⟨Z.ofChoice σ, fun M a => ⟨Z.change (σ M) a⟩, fun M =>
    (Z.change_vec _ _ _).map Z.unit.toLinearEquiv.toLinearMap⟩

end StructuredTQFT3

end BordismB

end
