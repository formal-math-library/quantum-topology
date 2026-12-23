import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.Object

/-!
# The spaces `X(V)` of an orthogonal spectrum as a functor of `V`

For an orthogonal spectrum `X` and a finite-dimensional inner product space `V` of dimension `d`,
the space `X(V)` is the balanced product of the orthonormal bases of `V` with `X d`
(`OrthogonalSpectrum.spaceAt`). An isometric embedding `φ : V → W` and a vector `z` of `W`
orthogonal to its image induce a map `X(V) → X(W)`; these maps are functorial and continuous.

## Main definitions

* `ComplementaryLemmas.ComplementFrame`: an orthonormal basis of the complement of the image of `φ`.
* `ComplementaryLemmas.spaceAtExtend`: the map `X(V) → X(W)` in the coordinates of such a basis.
* `ComplementaryLemmas.spaceAtMap`: the map `X(V) → X(W)` of `φ` and `z`.
-/

namespace ComplementaryLemmas

universe u

open CategoryTheory OnePoint Module OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild
open scoped RealInnerProductSpace

noncomputable section

variable {V W Z : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- An orthonormal basis of the orthogonal complement of the image of an isometric embedding
`φ : V → W`: orthonormal vectors orthogonal to the image, as many as the dimensions of `V` and `W`
differ by. -/
structure ComplementFrame (φ : V →ₗᵢ[ℝ] W) (m : ℕ) where
  /-- The vectors. -/
  b : Fin m → W
  orthonormal : Orthonormal ℝ b
  inner_eq_zero : ∀ v i, ⟪φ v, b i⟫ = 0
  finrank_add : finrank ℝ V + m = finrank ℝ W

namespace ComplementFrame

variable {φ : V →ₗᵢ[ℝ] W} {m : ℕ} (b : ComplementFrame φ m)

/-- The family of vectors of `W` that a family of vectors of `V` and the frame give together. -/
def append (v : Fin (finrank ℝ V) → V) : Fin (finrank ℝ W) → W :=
  Fin.append (φ ∘ v) b.b ∘ Fin.cast b.finrank_add.symm

theorem append_castAdd (v : Fin (finrank ℝ V) → V) (i : Fin (finrank ℝ V)) :
    b.append v (Fin.cast b.finrank_add (Fin.castAdd m i)) = φ (v i) := by
  rw [append, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left,
    Function.comp_apply]

theorem append_natAdd (v : Fin (finrank ℝ V) → V) (i : Fin m) :
    b.append v (Fin.cast b.finrank_add (Fin.natAdd _ i)) = b.b i := by
  rw [append, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]

theorem orthonormal_append {v : Fin (finrank ℝ V) → V} (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (b.append v) := by
  refine Orthonormal.comp ?_ _ (Fin.cast_injective _)
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left, Function.comp_apply, φ.inner_map_map,
      orthonormal_iff_ite.1 hv i j, Fin.castAdd_inj]
  · rw [Fin.append_left, Fin.append_right, if_neg]
    · exact b.inner_eq_zero _ _
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  · rw [Fin.append_left, Fin.append_right, if_neg, real_inner_comm]
    · exact b.inner_eq_zero _ _
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  · simp only [Fin.append_right, orthonormal_iff_ite.1 b.orthonormal i j, Fin.natAdd_inj]

/-- A change of both families by orthogonal matrices changes the whole family by their block
sum. -/
theorem append_balance (b' : ComplementFrame φ m) {v v' : Fin (finrank ℝ V) → V}
    (A : Matrix.orthogonalGroup (Fin (finrank ℝ V)) ℝ) (B : Matrix.orthogonalGroup (Fin m) ℝ)
    (hv : v' = fun j => ∑ i, A.1 i j • v i) (hb : b'.b = fun j => ∑ i, B.1 i j • b.b i) :
    b'.append v' = fun j => ∑ i, (blockOrth b.finrank_add A B).1 i j • b.append v i := by
  funext j
  let e := finSumFinEquiv.trans (finCongr b.finrank_add)
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hl (i : Fin (finrank ℝ V)) : e (Sum.inl i) = Fin.cast b.finrank_add (Fin.castAdd m i) := rfl
  have hr (i : Fin m) : e (Sum.inr i) = Fin.cast b.finrank_add (Fin.natAdd _ i) := rfl
  have hM (i j) : (blockOrth b.finrank_add A B).1 (e i) (e j) =
      Matrix.fromBlocks A.1 0 0 B.1 i j := by
    change Matrix.reindex e e (Matrix.fromBlocks A.1 0 0 B.1) (e i) (e j) = _
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  simp only [hM]
  rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_smul,
      Finset.sum_const_zero, add_zero, hl, append_castAdd]
    rw [hv, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul,
      Finset.sum_const_zero, zero_add, hr, append_natAdd]
    rw [hb]

/-- The vector of `W` with given coordinates in the frame. -/
def vec (w : Fin m → ℝ) : W := ∑ i, w i • b.b i

theorem inner_vec (v : V) (w : Fin m → ℝ) : ⟪φ v, b.vec w⟫ = 0 := by
  rw [vec, inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_right, b.inner_eq_zero, mul_zero]

/-- The frame of the complement of a composite: the image of the first frame and the second. -/
def comp {ψ : W →ₗᵢ[ℝ] Z} {n : ℕ} (b' : ComplementFrame ψ n) :
    ComplementFrame (ψ.comp φ) (m + n) where
  b := Fin.append (ψ ∘ b.b) b'.b
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left, Function.comp_apply, ψ.inner_map_map,
        orthonormal_iff_ite.1 b.orthonormal i j, Fin.castAdd_inj]
    · rw [Fin.append_left, Fin.append_right, if_neg]
      · exact b'.inner_eq_zero _ _
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
    · rw [Fin.append_left, Fin.append_right, if_neg, real_inner_comm]
      · exact b'.inner_eq_zero _ _
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
    · simp only [Fin.append_right, orthonormal_iff_ite.1 b'.orthonormal i j, Fin.natAdd_inj]
  inner_eq_zero v i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact (ψ.inner_map_map _ _).trans (b.inner_eq_zero v i)
    · rw [Fin.append_right]
      exact b'.inner_eq_zero _ _
  finrank_add := by rw [← b'.finrank_add, ← b.finrank_add, add_assoc]

theorem vec_comp {ψ : W →ₗᵢ[ℝ] Z} {n : ℕ} (b' : ComplementFrame ψ n) (w : Fin m → ℝ)
    (w' : Fin n → ℝ) : (b.comp b').vec (Fin.append w w') = ψ (b.vec w) + b'.vec w' := by
  rw [vec, Fin.sum_univ_add, vec, map_sum]
  simp only [comp, Fin.append_left, Fin.append_right, Function.comp_apply, map_smul]
  rfl

theorem append_comp {ψ : W →ₗᵢ[ℝ] Z} {n : ℕ} (b' : ComplementFrame ψ n)
    (v : Fin (finrank ℝ V) → V) : b'.append (b.append v) = (b.comp b').append v := by
  have h : ψ ∘ b.append v =
      Fin.append ((ψ.comp φ) ∘ v) (ψ ∘ b.b) ∘ Fin.cast b.finrank_add.symm := by
    funext i
    obtain ⟨i, rfl⟩ := (finCongr b.finrank_add).surjective i
    rw [Function.comp_apply, Function.comp_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [append_castAdd, Fin.append_left]
      rfl
    · rw [append_natAdd, Fin.append_right]
      rfl
  rw [append, h, Fin.append_cast_left, Fin.append_assoc]
  rfl

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- An orthonormal basis of the complement that Mathlib chooses. -/
def std (φ : V →ₗᵢ[ℝ] W) : ComplementFrame φ (finrank ℝ (LinearMap.range φ.toLinearMap)ᗮ) where
  b i := stdOrthonormalBasis ℝ (LinearMap.range φ.toLinearMap)ᗮ i
  orthonormal := (stdOrthonormalBasis ℝ
    (LinearMap.range φ.toLinearMap)ᗮ).orthonormal.comp_linearIsometry (Submodule.subtypeₗᵢ _)
  inner_eq_zero v i := Submodule.inner_right_of_mem_orthogonal
    (LinearMap.mem_range_self φ.toLinearMap v) (stdOrthonormalBasis ℝ _ i).2
  finrank_add := by
    rw [← Submodule.finrank_add_finrank_orthogonal (LinearMap.range φ.toLinearMap),
      LinearMap.finrank_range_of_inj φ.injective]

/-- A vector orthogonal to the image of `φ` is the combination of the frame with its inner products
as coefficients. -/
theorem vec_inner {z : W} (hz : ∀ v, ⟪φ v, z⟫ = 0) : b.vec (fun i => ⟪b.b i, z⟫) = z := by
  have ho := b.orthonormal_append (stdOrthonormalBasis ℝ V).orthonormal
  let e := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    (Fintype.card_fin _)).ge
  have he : ∀ i, e i = b.append (stdOrthonormalBasis ℝ V) i := fun i => by
    simp only [e, OrthonormalBasis.coe_mk]
  conv_rhs => rw [← e.sum_repr' z]
  simp only [he]
  rw [← (finCongr b.finrank_add).sum_comp, Fin.sum_univ_add]
  simp only [finCongr_apply, append_castAdd, append_natAdd, hz, zero_smul, Finset.sum_const_zero,
    zero_add]
  rfl

/-- The matrix by which two frames of the same complement differ. -/
def change (b' : ComplementFrame φ m) : Matrix.orthogonalGroup (Fin m) ℝ :=
  ⟨Matrix.of fun i j => ⟪b.b i, b'.b j⟫, (Matrix.mem_orthogonalGroup_iff _ _).2 <| by
    ext i k
    have h := congrArg (fun z => ⟪b.b i, z⟫) (b'.vec_inner fun v => b.inner_eq_zero v k)
    simp only [vec, inner_sum, inner_smul_right] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 b.orthonormal i k, ← h]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, mul_comm,
        real_inner_comm (b.b k)]⟩

theorem eq_sum_change (b' : ComplementFrame φ m) :
    b'.b = fun j => ∑ i, (b.change b').1 i j • b.b i :=
  funext fun j => (b.vec_inner fun v => b'.inner_eq_zero v j).symm

/-- The coordinates of a vector in two frames differ by the matrix of the frames. -/
theorem change_mulVec (b' : ComplementFrame φ m) {w w' : Fin m → ℝ} (h : b.vec w = b'.vec w') :
    (b.change b').1.mulVec w' = w := by
  funext i
  have h₁ : ⟪b.b i, b.vec w⟫ = w i := b.orthonormal.inner_right_fintype w i
  rw [← h₁, h, vec, inner_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]; rfl

end ComplementFrame

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]

/-- The point `[v, x]` of `X(V)`, for an orthonormal basis `v` of `V` and a point `x` of `X d`. -/
def spaceAtMk (X : OrthogonalSpectrum.{u}) (v : Fin (finrank ℝ V) → V) (hv : Orthonormal ℝ v)
    (x : X.X (finrank ℝ V)) : X.spaceAt V :=
  Quot.mk _ (.inl ⟨v, hv⟩, x)

/-- The map `X(V) → X(W)` of an isometric embedding `φ : V → W` and a point `w` of the sphere of
the complement of its image, in the coordinates of a frame `b` of this complement: a basis `v` of
`V` and a point `x` go to the basis `(φ v, b)` and the point `σ(x, w)`. -/
def spaceAtExtend (X : OrthogonalSpectrum.{u}) {φ : V →ₗᵢ[ℝ] W} {m : ℕ} (b : ComplementFrame φ m)
    (w : OnePoint (Fin m → ℝ)) : X.spaceAt V → X.spaceAt W :=
  Quot.map (fun p => (p.1.map (fun v => ⟨b.append v.1, b.orthonormal_append v.2⟩) id,
    X.σ _ m _ b.finrank_add p.2 w)) (by
    rintro _ _ (⟨p, q, hp, hq⟩ | ⟨v, v', A, x, h⟩)
    · refine .collapse _ _ (hp.imp ?_ ?_) (hq.imp ?_ ?_) <;> intro e <;> dsimp only <;> rw [e]
      exacts [rfl, X.σ_base _ _ _ _ _, rfl, X.σ_base _ _ _ _ _]
    · dsimp only [Sum.map_inl]
      rw [σ_act_left]
      refine .balance _ _ _ _ (b.append_balance b A 1 h ?_)
      funext j
      simp only [OneMemClass.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true])

/-- The map `X(V) → X(W)` depends on the vector of `W`, not on the frame. -/
theorem spaceAtExtend_eq (X : OrthogonalSpectrum.{u}) {φ : V →ₗᵢ[ℝ] W} {m : ℕ}
    (b b' : ComplementFrame φ m) {w w' : Fin m → ℝ} (h : b.vec w = b'.vec w') :
    spaceAtExtend X b (w : OnePoint (Fin m → ℝ)) =
      spaceAtExtend X b' (w' : OnePoint (Fin m → ℝ)) := by
  funext q
  obtain ⟨⟨v | v, x⟩, rfl⟩ := Quot.exists_rep q
  · symm
    have hσ := X.σ_equivariant _ m _ b.finrank_add 1 (b.change b') (blockOrth b.finrank_add 1 _)
      rfl x w'
    have hw : OnePoint.map ((b.change b').1.mulVec) (w' : OnePoint (Fin m → ℝ)) = w :=
      congrArg OnePoint.some (b.change_mulVec b' h)
    rw [X.act_one, hw] at hσ
    refine (Quot.sound (SpaceAtRel.balance ⟨b.append v.1, b.orthonormal_append v.2⟩
      ⟨b'.append v.1, b'.orthonormal_append v.2⟩ (blockOrth b.finrank_add 1 (b.change b')) _
      (b.append_balance b' 1 (b.change b') ?_ (b.eq_sum_change b')))).trans
      (congrArg (fun y => Quot.mk _ (_, y)) hσ.symm)
    funext j
    simp only [OneMemClass.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · exact Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl))

theorem spaceAtExtend_comp (X : OrthogonalSpectrum.{u}) {φ : V →ₗᵢ[ℝ] W} {ψ : W →ₗᵢ[ℝ] Z} {m n : ℕ}
    (b : ComplementFrame φ m) (b' : ComplementFrame ψ n) (w : Fin m → ℝ) (w' : Fin n → ℝ) (q) :
    spaceAtExtend X b' (w' : OnePoint (Fin n → ℝ))
      (spaceAtExtend X b (w : OnePoint (Fin m → ℝ)) q) =
      spaceAtExtend X (b.comp b') (Fin.append w w' : Fin (m + n) → ℝ) q := by
  obtain ⟨⟨v | v, x⟩, rfl⟩ := Quot.exists_rep q
  · change spaceAtMk X (b'.append (b.append v.1)) _ (X.σ _ n _ _ (X.σ _ m _ _ x w) w') =
      spaceAtMk X ((b.comp b').append v.1) _ (X.σ _ (m + n) _ _ x _)
    rw [X.σ_assoc]
    congr 1
    exact b.append_comp b' v.1
  · exact Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl))

/-- The map `X(V) → X(W)` of an isometric embedding `φ : V → W` and a vector `z` of `W` orthogonal
to its image (of any other vector only the part orthogonal to the image counts). -/
def spaceAtMap (X : OrthogonalSpectrum.{u}) (φ : V →ₗᵢ[ℝ] W) (z : W) : X.spaceAt V → X.spaceAt W :=
  spaceAtExtend X (ComplementFrame.std φ)
    ((fun i => ⟪(ComplementFrame.std φ).b i, z⟫ : Fin _ → ℝ) : OnePoint (Fin _ → ℝ))

/-- In every frame of the complement the map of `φ` and `z` is given by the coordinates of `z`. -/
theorem spaceAtExtend_eq_map (X : OrthogonalSpectrum.{u}) {φ : V →ₗᵢ[ℝ] W} {m : ℕ}
    (b : ComplementFrame φ m) (w : Fin m → ℝ) :
    spaceAtExtend X b (w : OnePoint (Fin m → ℝ)) = spaceAtMap X φ (b.vec w) := by
  have h := (ComplementFrame.std φ).finrank_add.trans b.finrank_add.symm
  obtain rfl : m = finrank ℝ (LinearMap.range φ.toLinearMap)ᗮ := by omega
  exact spaceAtExtend_eq X b _ (((ComplementFrame.std φ).vec_inner fun v => b.inner_vec v w).symm)

theorem spaceAtMap_comp (X : OrthogonalSpectrum.{u}) (φ : V →ₗᵢ[ℝ] W) (ψ : W →ₗᵢ[ℝ] Z) {y : W}
    {z : Z} (hy : ∀ v, ⟪φ v, y⟫ = 0) (hz : ∀ v, ⟪ψ v, z⟫ = 0) (q : X.spaceAt V) :
    spaceAtMap X ψ z (spaceAtMap X φ y q) = spaceAtMap X (ψ.comp φ) (ψ y + z) q := by
  rw [spaceAtMap, spaceAtMap, spaceAtExtend_comp, spaceAtExtend_eq_map, ComplementFrame.vec_comp,
    ComplementFrame.vec_inner _ hy, ComplementFrame.vec_inner _ hz]

theorem spaceAtMap_zero_comp (X : OrthogonalSpectrum.{u}) (φ : V →ₗᵢ[ℝ] W) (ψ : W →ₗᵢ[ℝ] Z)
    (q : X.spaceAt V) : spaceAtMap X ψ 0 (spaceAtMap X φ 0 q) = spaceAtMap X (ψ.comp φ) 0 q := by
  rw [spaceAtMap_comp X _ _ (fun _ => inner_zero_right _) (fun _ => inner_zero_right _), map_zero,
    zero_add]

theorem spaceAtMap_id (X : OrthogonalSpectrum.{u}) (q : X.spaceAt V) :
    spaceAtMap X LinearIsometry.id 0 q = q := by
  let b : ComplementFrame (LinearIsometry.id : V →ₗᵢ[ℝ] V) 0 :=
    { b := Fin.elim0, orthonormal := ⟨fun i => i.elim0, fun i => i.elim0⟩
      inner_eq_zero := fun _ i => i.elim0, finrank_add := rfl }
  have hb : b.vec 0 = 0 := Finset.sum_eq_zero fun i _ => i.elim0
  rw [← hb, ← spaceAtExtend_eq_map]
  obtain ⟨⟨v | v, x⟩, rfl⟩ := Quot.exists_rep q
  · change spaceAtMk X (b.append v.1) _ (X.σ _ 0 _ _ x _) = spaceAtMk X v.1 v.2 x
    rw [X.σ_zero]
    congr 1
    funext i
    exact b.append_castAdd v.1 i
  · exact Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl))

theorem spaceAtExtend_base (X : OrthogonalSpectrum.{u}) {φ : V →ₗᵢ[ℝ] W} {m : ℕ}
    (b : ComplementFrame φ m) (w : OnePoint (Fin m → ℝ)) :
    spaceAtExtend X b w (X.spaceAtBase V) = X.spaceAtBase W :=
  Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl))

theorem spaceAtMap_base (X : OrthogonalSpectrum.{u}) (φ : V →ₗᵢ[ℝ] W) (z : W) :
    spaceAtMap X φ z (X.spaceAtBase V) = X.spaceAtBase W :=
  spaceAtExtend_base X _ _

theorem spaceAtExtend_infty (X : OrthogonalSpectrum.{u}) {φ : V →ₗᵢ[ℝ] W} {m : ℕ}
    (b : ComplementFrame φ m) (q : X.spaceAt V) : spaceAtExtend X b ∞ q = X.spaceAtBase W := by
  obtain ⟨⟨v, x⟩, rfl⟩ := Quot.exists_rep q
  exact Quot.sound (.collapse _ _ (.inr (X.σ_infty _ _ _ _ _)) (.inl rfl))

/-- The maps of isometric embeddings, frames and points of spheres that depend continuously on a
parameter `t` in a locally compact space are jointly continuous in `t` and the point of `X(V)`. -/
theorem continuous_spaceAtExtend (X : OrthogonalSpectrum.{u}) {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] {m : ℕ} {φ : T → V →ₗᵢ[ℝ] W}
    (hφ : Continuous fun p : T × V => φ p.1 p.2)
    (b : ∀ t, ComplementFrame (φ t) m) (hb : ∀ i, Continuous fun t => (b t).b i)
    {w : T → OnePoint (Fin m → ℝ)} (hw : Continuous w) :
    Continuous fun p : T × X.spaceAt V => spaceAtExtend X (b p.1) (w p.1) p.2 := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t⟩⟩
  · exact continuous_of_const fun p => isEmptyElim p.1
  have hd := (b t).finrank_add
  have hv : Continuous fun p : T × {v : Fin (finrank ℝ V) → V // Orthonormal ℝ v} =>
      (⟨(b p.1).append p.2.1, (b p.1).orthonormal_append p.2.2⟩ :
        {v : Fin (finrank ℝ W) → W // Orthonormal ℝ v}) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    obtain ⟨i, rfl⟩ := (finCongr hd).surjective i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (hφ.comp (continuous_fst.prodMk ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_snd)))).congr fun p =>
          ((b p.1).append_castAdd p.2.1 i).symm
    · exact ((hb i).comp continuous_fst).congr fun p => ((b p.1).append_natAdd p.2.1 i).symm
  have hs : Continuous fun p : T × ({v : Fin (finrank ℝ V) → V // Orthonormal ℝ v} ⊕ Unit) =>
      (p.2.map (fun v => ⟨(b p.1).append v.1, (b p.1).orthonormal_append v.2⟩) id :
        {v : Fin (finrank ℝ W) → W // Orthonormal ℝ v} ⊕ Unit) := by
    rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff']
    exact continuous_sum_dom.2 ⟨continuous_inl.comp hv, continuous_inr.comp continuous_snd⟩
  refine isQuotientMap_quot_mk.continuous_lift_prod_right (g := fun p : T × X.spaceAt V =>
    spaceAtExtend X (b p.1) (w p.1) p.2) (continuous_quot_mk.comp (Continuous.prodMk ?_ ?_))
  · exact hs.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · exact (X.continuous_σ _ m _ hd).comp
      ((continuous_snd.comp continuous_snd).prodMk (hw.comp continuous_fst))

/-- The map `X(V) → Y(V)` of a map of orthogonal spectra. -/
def spaceAtHom {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) : X.spaceAt V → Y.spaceAt V :=
  Quot.map (Prod.map id (f.f _)) (by
    rintro _ _ (⟨p, q, hp, hq⟩ | ⟨v, v', A, x, h⟩)
    · exact .collapse _ _ (hp.imp_right fun e => (congrArg (f.f _) e).trans (f.f_base _))
        (hq.imp_right fun e => (congrArg (f.f _) e).trans (f.f_base _))
    · have := SpaceAtRel.balance (X := Y) v v' A (f.f _ x) h
      rwa [← f.f_act] at this)

theorem continuous_spaceAtHom {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    Continuous (spaceAtHom f : X.spaceAt V → Y.spaceAt V) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.prodMap (f.continuous_f _)))

theorem spaceAtHom_base {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    spaceAtHom f (X.spaceAtBase V) = Y.spaceAtBase V :=
  Quot.sound (.collapse _ _ (.inl rfl) (.inl rfl))

theorem spaceAtHom_id (X : OrthogonalSpectrum.{u}) (q : X.spaceAt V) : spaceAtHom (𝟙 X) q = q := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep q
  rfl

theorem spaceAtHom_comp {X Y Z : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (q : X.spaceAt V) :
    spaceAtHom (f ≫ g) q = spaceAtHom g (spaceAtHom f q) := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep q
  rfl

theorem spaceAtHom_extend {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) {φ : V →ₗᵢ[ℝ] W} {m : ℕ}
    (b : ComplementFrame φ m) (w : OnePoint (Fin m → ℝ)) (q : X.spaceAt V) :
    spaceAtHom f (spaceAtExtend X b w q) = spaceAtExtend Y b w (spaceAtHom f q) := by
  obtain ⟨⟨v, x⟩, rfl⟩ := Quot.exists_rep q
  exact congrArg (fun y => Quot.mk _ (_, y)) (f.f_σ _ _ _ _ _ _)

theorem spaceAtHom_map {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (φ : V →ₗᵢ[ℝ] W) (z : W)
    (q : X.spaceAt V) : spaceAtHom f (spaceAtMap X φ z q) = spaceAtMap Y φ z (spaceAtHom f q) :=
  spaceAtHom_extend f _ _ q

/-- The maps of isometries between spaces of equal dimension that depend continuously on a
parameter `t` in a locally compact space are jointly continuous in `t` and the point of `X(V)`. -/
theorem continuous_spaceAtMap_zero (X : OrthogonalSpectrum.{u}) {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] {φ : T → V →ₗᵢ[ℝ] W} (hφ : Continuous fun p : T × V => φ p.1 p.2)
    (h : finrank ℝ V = finrank ℝ W) :
    Continuous fun p : T × X.spaceAt V => spaceAtMap X (φ p.1) 0 p.2 := by
  let b (t : T) : ComplementFrame (φ t) 0 :=
    { b := Fin.elim0, orthonormal := ⟨fun i => i.elim0, fun i => i.elim0⟩
      inner_eq_zero := fun _ i => i.elim0, finrank_add := h }
  have hb (t : T) : (b t).vec 0 = 0 := Finset.sum_eq_zero fun i _ => i.elim0
  refine (continuous_spaceAtExtend X hφ b (fun i => i.elim0)
    (continuous_const (y := ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))))).congr fun p => ?_
  rw [spaceAtExtend_eq_map, hb]

/-- The map of an isometric embedding and a vector is continuous. -/
theorem continuous_spaceAtMap (X : OrthogonalSpectrum.{u}) (φ : V →ₗᵢ[ℝ] W) (z : W) :
    Continuous (spaceAtMap X φ z) :=
  (continuous_spaceAtExtend X (T := Unit) (φ.continuous.comp continuous_snd)
    (fun _ => ComplementFrame.std φ) (fun _ => continuous_const) continuous_const).comp
      (continuous_const (y := ()) |>.prodMk continuous_id)

end

end ComplementaryLemmas
