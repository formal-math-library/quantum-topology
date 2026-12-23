import Canon.Lemmas.FactorizationHomology.CubeInvariant
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.ChainFactorization.CentralActions
import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps

/-!
# Algebras over the little cubes in a join-semilattice

In a join-semilattice every element `b` gives an algebra over the little `d`-cubes, whose value
at a union of cubes is `b` if there is a cube and the least element otherwise, and every algebra
is of this form.

## Main definitions and results

* `ChainFactorization.cubeAlgebra`, with `ChainFactorization.oneCubeValue_cubeAlgebra`.
* `ChainFactorization.eq_cubeAlgebra`: every algebra is one of these.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {d : ℕ}

open Classical in
/-- The functor that replaces a true member by `b` and a false one by the least element. -/
def truthScale (b : L) : PropFam.{u} ⥤ JoinFam L where
  obj X := ⟨X.card, fun a => if X.mem a then b else ⊥⟩
  map {X Y} f := ⟨f.1, fun a c h => by
    change (if _ then _ else _) ≤ (if _ then _ else _)
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (f.2 a c h h₁) h₂
    · exact bot_le
    · exact le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of the algebra of `b`. -/
def cubeAlgebraMap (d : ℕ) (b : L) : (cubeFamilies.{u} d : SSet.{u}) ⟶ nerve (JoinFam L) :=
  ((cubeFamilies d).ι ≫ FrOp.ofInvariant
      (fun Q : Piece d => Nonempty (Emb1 (Sum.inl 1 : Piece d) Q))
    fun _ _ e h => h.map e.comp) ≫ nerveMap (truthScale b)

/-- The map of the algebra of `b` is a symmetric monoidal functor. -/
theorem isSymMonFunctor_cubeAlgebraMap (b : L) :
    IsSymMonFunctor (cubeFamilies.proj.{u} d) (JoinFam.proj L) (cubeAlgebraMap d b) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨e, hm⟩ he
  obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
  obtain ⟨hX, hY, hr⟩ := pieces_of_edge_mem_cubeFamilies f hm
  change IsCoCartesianEdge _ ((nerveMap (truthScale b)).app _ ((FrOp.ofInvariant _ _).app _
    ((FrOp.ofNerve d).app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
  rw [FrOp.ofInvariant_app_edge, nerveMap_app_mk₁]
  refine JoinFam.isCoCartesianEdge_of_le_sup _ fun j => ?_
  by_cases hj : Nonempty (Emb1 (Sum.inl 1 : Piece d) (Y.piece j))
  · obtain ⟨i, hi, hc⟩ := exists_cube_of_isCoCartesianEdge_cubeFamilies f hX hY hr he j hj
    refine le_of_eq_of_le (if_pos hj) (le_of_eq_of_le ?_ (JoinFam.le_push _ _ (a := i) hi))
    exact (if_pos hc).symm
  · exact le_of_eq_of_le (if_neg hj) bot_le

/-- The algebra over the little `d`-cubes of the element `b`. -/
def cubeAlgebra (d : ℕ) (b : L) :
    (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (cubeAlgebraMap d b),
    (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _)
      (isSymMonFunctor_cubeAlgebraMap b).1),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsSymMonFunctor _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact isSymMonFunctor_cubeAlgebraMap b)⟩

/-- The map of the algebra of `b` is the given one. -/
theorem algebraFunctor_cubeAlgebra (b : L) :
    algebraFunctor (cubeAlgebra d b) = cubeAlgebraMap d b :=
  (homVertexEquiv _ _).symm_apply_apply _

/-- The family of unions of `k i` cubes, as an object. -/
def cubesVertex {m : ℕ} (k : Fin m → ℕ) : (cubeFamilies.{u} d : SSet.{u}) _⦋0⦌ :=
  ⟨FrOp.vertex (FrFam.of fun i => Sum.inl (k i)),
    (vertex_mem_cubeFamilies_iff _).2 fun i => ⟨k i, rfl⟩⟩

/-- Every object is one of these. -/
theorem exists_eq_cubesVertex (s : (cubeFamilies.{u} d : SSet.{u}) _⦋0⦌) :
    ∃ (m : ℕ) (k : Fin m → ℕ), s = cubesVertex k := by
  obtain ⟨v, hv⟩ := s
  have hv' : FrOp.vertex (FrOp.family v) ∈ (cubeFamilies.{u} d).obj (op ⦋0⦌) :=
    (FrOp.vertex_family v).symm ▸ hv
  have h := (vertex_mem_cubeFamilies_iff _).1 hv'
  generalize hX : FrOp.family v = X at h
  obtain ⟨⟨m⟩, P⟩ := X
  choose k hk using h
  have hP : P = fun i => Sum.inl (k i) := funext hk
  exact ⟨m, k, Subtype.ext ((FrOp.vertex_family v).symm.trans ((congrArg FrOp.vertex hX).trans
    (congrArg (fun Q : Fin m → Piece d => FrOp.vertex (FrFam.of Q)) hP)))⟩

variable (B : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌)

/-- The value of an algebra at a member of a family of unions of cubes. -/
def cubeValue {m : ℕ} (k : Fin m → ℕ) (j : Fin m) : L :=
  JoinFam.memOr (JoinFam.vertexFam ((algebraFunctor B).app _ (cubesVertex k))) ⊥ j

/-- The values of an algebra over a coCartesian edge of unions of cubes. -/
theorem exists_cubeValue_edge {m l : ℕ} (k : Fin m → ℕ) (α : Fin m → Option (Fin l)) :
    ∃ N : Fin l → ℕ, (∀ j, N j = ∑ i with α i = some j, k i) ∧
      (∀ i j, α i = some j → cubeValue B k i ≤ cubeValue B N j) ∧
      ∀ j (c : L), (∀ i, α i = some j → cubeValue B k i ≤ c) → cubeValue B N j ≤ c := by
  obtain ⟨N, f, hf, hN, hα, he⟩ := exists_isCoCartesianEdge_cubeFamilies.{u} (n := d) k α
  let e : (cubeFamilies.{u} d : SSet.{u}) _⦋1⦌ := ⟨_, hf⟩
  have h1 : (cubeFamilies.{u} d : SSet.{u}).δ 1 e = cubesVertex k :=
    Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ f)
  have h0 : (cubeFamilies.{u} d : SSet.{u}).δ 0 e = cubesVertex N :=
    Subtype.ext (FrOp.δ_zero_ofNerve_app_mk₁ f)
  obtain ⟨h₁, h₂⟩ := JoinFam.memOr_edge (algebraFunctor B) (isSymMonFunctor_algebraFunctor B).1 e
    ((FrFam.indexFunctor d).map f) (FrOp.proj_app_edge f)
  rw [h1, h0] at h₁ h₂
  have hc := (isSymMonFunctor_algebraFunctor B).2 e he
  exact ⟨N, hN, fun i j h => h₁ i j ((congrFun hα i).trans h),
    fun j c hj => h₂ hc j c fun i hi => hj i ((congrFun hα i).symm.trans hi)⟩

/-- The value at one cube. -/
def oneCubeValue : L :=
  cubeValue B (fun _ : Fin 1 => 1) 0

/-- A single cube in a family of single cubes has the value at one cube. -/
theorem cubeValue_ones {m : ℕ} (i : Fin m) :
    cubeValue B (fun _ : Fin m => 1) i = oneCubeValue B := by
  classical
  obtain ⟨N, hN, h₁, h₂⟩ := exists_cubeValue_edge B (fun _ : Fin m => 1)
    (fun i' => if i' = i then some (0 : Fin 1) else none)
  obtain rfl : N = fun _ => 1 := funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hN, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_eq_one]
    exact ⟨i, by ext; simp⟩
  refine le_antisymm (h₁ i 0 (if_pos rfl)) (h₂ 0 _ fun i' hi' => ?_)
  split_ifs at hi' with h
  rw [h]

open Classical in
/-- Every algebra has the value at one cube at every member with a cube and the least element
elsewhere. -/
theorem cubeValue_eq {l : ℕ} (N : Fin l → ℕ) (j : Fin l) :
    cubeValue B N j = if 0 < N j then oneCubeValue B else ⊥ := by
  obtain ⟨N', hN, h₁, h₂⟩ := exists_cubeValue_edge B
      (fun _ : Fin (Fintype.card (Σ a, Fin (N a))) => 1)
    fun i => some ((Fintype.equivFin (Σ a, Fin (N a))).symm i).1
  obtain rfl : N' = N := funext fun a => by
    rw [hN, Finset.sum_const, smul_eq_mul, mul_one]
    conv_rhs => rw [← Fintype.card_fin (N a)]
    refine (Finset.card_bij (fun b _ => Fintype.equivFin (Σ a, Fin (N a)) ⟨a, b⟩)
      (fun b _ => by simp) (fun b _ b' _ e => by simpa using e) fun i hi => ?_).symm
    obtain ⟨⟨a', b⟩, rfl⟩ := (Fintype.equivFin (Σ a, Fin (N a))).surjective i
    obtain rfl : a' = a := by simpa using hi
    exact ⟨b, Finset.mem_univ _, rfl⟩
  split_ifs with h
  · refine le_antisymm (h₂ j _ fun i _ => le_of_eq (cubeValue_ones B i)) ?_
    refine le_of_eq_of_le (cubeValue_ones B (Fintype.equivFin _ ⟨j, ⟨0, h⟩⟩)).symm (h₁ _ j ?_)
    rw [Equiv.symm_apply_apply]
  · refine le_bot_iff.1 (h₂ j _ fun i hi => absurd ?_ h)
    exact Option.some_injective _ hi ▸
      Fin.pos ((Fintype.equivFin (Σ a, Fin (N' a))).symm i).2

/-- The values of the algebra of `b`. -/
theorem oneCubeValue_cubeAlgebra (b : L) : oneCubeValue (cubeAlgebra d b) = b := by
  unfold oneCubeValue cubeValue
  rw [algebraFunctor_cubeAlgebra]
  change JoinFam.memOr (JoinFam.vertexFam ((nerveMap (truthScale b)).app _
    ((FrOp.ofInvariant _ _).app _ (FrOp.vertex _)))) ⊥ _ = b
  rw [FrOp.ofInvariant_app_vertex]
  refine (dif_pos Nat.one_pos).trans ?_
  exact if_pos ⟨Emb1.id _⟩

/-- Two algebras with the same value at one cube are equal. -/
theorem eq_of_oneCubeValue_eq
    {B B' : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
    (h : oneCubeValue B = oneCubeValue B') : B = B' := by
  refine Subtype.ext (JoinFam.symm_injective (JoinFam.hom_ext
    ((isSymMonFunctor_algebraFunctor B).1.trans (isSymMonFunctor_algebraFunctor B').1.symm)
        fun s => ?_))
  obtain ⟨m, k, rfl⟩ := exists_eq_cubesVertex s
  have hcard : ∀ B'' : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌,
      (JoinFam.vertexFam ((algebraFunctor B'').app _ (cubesVertex k))).card = m := fun B'' =>
    (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (cubesVertex k))
        (isSymMonFunctor_algebraFunctor B'').1)).trans
      (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
        (FrOp.proj_app_vertex _))
  refine ComposableArrows.ext₀ (JoinFam.ext_memOr (hcard B) (hcard B') ⊥ fun j => ?_)
  exact (cubeValue_eq B k j).trans (h ▸ (cubeValue_eq B' k j).symm)

/-- Every algebra over the little cubes is the algebra of its value at one cube. -/
theorem eq_cubeAlgebra : B = cubeAlgebra d (oneCubeValue B) :=
  eq_of_oneCubeValue_eq (oneCubeValue_cubeAlgebra _).symm

end ChainFactorization
