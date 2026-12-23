import Canon.Lemmas.ComplementaryLemmas.GeometricProducts.Shifted

/-!
# Sums of families of representations

The representations `⊕ᵢ Vᵢ` of the finite families of subrepresentations of a universe have direct
sums: the sum of two families has the members of both.
-/

namespace ComplementaryLemmas.GeometricProducts

universe u w

open CategoryTheory CoordinateFree
open scoped RealInnerProductSpace

noncomputable section

section Families

variable {P : Type u}

/-- The family with the members of `I` and those of `J`. -/
def addFamily (I J : PosetFamily P) : PosetFamily P :=
  PosetFamily.mk (I.card + J.card) (Fin.append I.obj J.obj)

variable [Preorder P]

theorem familyHom_ext {I J : PosetFamily P} {f g : I ⟶ J}
    (h : ∀ i, PosetFamily.Hom.toEmbedding f i = PosetFamily.Hom.toEmbedding g i) : f = g := by
  obtain ⟨⟨f⟩, _⟩ := f
  obtain ⟨⟨g⟩, _⟩ := g
  obtain rfl : f = g := DFunLike.ext f g h
  rfl

/-- The injection of index sets of two injections. -/
def addEmbedding {n n' m m' : ℕ} (f : Fin n ↪ Fin n') (g : Fin m ↪ Fin m') :
    Fin (n + m) ↪ Fin (n' + m') :=
  finSumFinEquiv.symm.toEmbedding.trans ((f.sumMap g).trans finSumFinEquiv.toEmbedding)

theorem addEmbedding_castAdd {n n' m m' : ℕ} (f : Fin n ↪ Fin n') (g : Fin m ↪ Fin m')
    (i : Fin n) : addEmbedding f g (Fin.castAdd m i) = Fin.castAdd m' (f i) := by
  simp [addEmbedding]

theorem addEmbedding_natAdd {n n' m m' : ℕ} (f : Fin n ↪ Fin n') (g : Fin m ↪ Fin m')
    (i : Fin m) : addEmbedding f g (Fin.natAdd n i) = Fin.natAdd n' (g i) := by
  simp [addEmbedding]

theorem addEmbedding_trans {n n' n'' m m' m'' : ℕ} (f : Fin n ↪ Fin n') (g : Fin m ↪ Fin m')
    (f' : Fin n' ↪ Fin n'') (g' : Fin m' ↪ Fin m'') (i : Fin (n + m)) :
    addEmbedding (f.trans f') (g.trans g') i = addEmbedding f' g' (addEmbedding f g i) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [addEmbedding_castAdd, addEmbedding_castAdd, addEmbedding_castAdd]
    rfl
  · rw [addEmbedding_natAdd, addEmbedding_natAdd, addEmbedding_natAdd]
    rfl

theorem append_le_append {n n' m m' : ℕ} {a : Fin n → P} {b : Fin m → P} {a' : Fin n' → P}
    {b' : Fin m' → P} {f : Fin n ↪ Fin n'} {g : Fin m ↪ Fin m'} (hf : ∀ i, a i ≤ a' (f i))
    (hg : ∀ i, b i ≤ b' (g i)) (i : Fin (n + m)) :
    Fin.append a b i ≤ Fin.append a' b' (addEmbedding f g i) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [addEmbedding_castAdd, Fin.append_left, Fin.append_left]
    exact hf i
  · rw [addEmbedding_natAdd, Fin.append_right, Fin.append_right]
    exact hg i

/-- The sum of two families, as a functor. -/
def familyAdd : PosetFamily P × PosetFamily P ⥤ PosetFamily P where
  obj I := addFamily I.1 I.2
  map f := PosetFamily.Hom.mk
    (addEmbedding (PosetFamily.Hom.toEmbedding f.1) (PosetFamily.Hom.toEmbedding f.2))
    (append_le_append (PosetFamily.Hom.le f.1) (PosetFamily.Hom.le f.2))
  map_id I := familyHom_ext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact addEmbedding_castAdd _ _ i
    · exact addEmbedding_natAdd _ _ i
  map_comp f g := familyHom_ext (addEmbedding_trans _ _ _ _)

/-- The inclusion of `I` in `I + J`. -/
def familyInl : CategoryTheory.Prod.fst (PosetFamily P) (PosetFamily P) ⟶ familyAdd where
  app I := PosetFamily.Hom.mk (Fin.castAddEmb I.2.card) fun i =>
    (Fin.append_left (PosetFamily.obj I.1) (PosetFamily.obj I.2) i).ge
  naturality _ _ _ := familyHom_ext fun i => (addEmbedding_castAdd _ _ i).symm

/-- The inclusion of `J` in `I + J`. -/
def familyInr : CategoryTheory.Prod.snd (PosetFamily P) (PosetFamily P) ⟶ familyAdd where
  app I := PosetFamily.Hom.mk (Fin.natAddEmb I.1.card) fun i =>
    (Fin.append_right (PosetFamily.obj I.1) (PosetFamily.obj I.2) i).ge
  naturality _ _ _ := familyHom_ext fun i => (addEmbedding_natAdd _ _ i).symm

end Families

variable {K : Type w} [CommGroup K] [TopologicalSpace K] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (𝒰 : GUniverse K U) (H : Subgroup K)

theorem inner_extendFamily {m n l : ℕ} {V : Fin m → Type u} {W : Fin n → Type u}
    {Z : Fin l → Type u} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℝ (W j)]
    [∀ j, NormedAddCommGroup (Z j)] [∀ j, InnerProductSpace ℝ (Z j)] {f : Fin m ↪ Fin l}
    {g : Fin n ↪ Fin l} (hfg : ∀ i j, f i ≠ g j) (φ : ∀ i, V i →ₗᵢ[ℝ] Z (f i))
    (ψ : ∀ i, W i →ₗᵢ[ℝ] Z (g i)) (x : PiLp 2 V) (y : PiLp 2 W) :
    ⟪extendFamily f φ x, extendFamily g ψ y⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k ∈ Set.range f
  · obtain ⟨i, rfl⟩ := h
    rw [extendFamily_apply_of_notMem g ψ y fun ⟨j, hj⟩ => hfg i j hj.symm, inner_zero_right]
  · rw [extendFamily_apply_of_notMem f φ x h, inner_zero_left]

/-- The direct sums of the representations `⊕ᵢ Vᵢ`. -/
def familySums : DirectSums (familyRep 𝒰 H) where
  add := familyAdd
  inl := familyInl
  inr := familyInr
  inner_eq_zero _ _ x y := inner_extendFamily
    (fun i _ h => (Nat.le_add_right _ _).not_gt (congrArg Fin.val h ▸ i.isLt)) _ _ x y

end

end ComplementaryLemmas.GeometricProducts
