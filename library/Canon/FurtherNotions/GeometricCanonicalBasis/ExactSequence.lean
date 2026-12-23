import Canon.Lemmas.GeometricCanonicalBasis.FibreRank
import Canon.FurtherNotions.GeometricCanonicalBasis.StableFlag

/-!
# Exact sequences of representations of a graph

Over the vertices `I` of an oriented graph let `W`, `V`, `T` be graded vector spaces with parts
`k ^ w i`, `k ^ (t i + w i)`, `k ^ t i`. A family over a scheme `S` of exact sequences
`0 → W → V → T → 0` of representations of the graph consists of three families of representations
and of matrices of functions for the two maps. The functor `repSequenceFunctor out inn k t w` sends
`S` to the set of these families.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} (out inn : Ω → I) (k : Type u) [Field k]

/-- A family over the scheme `S` of exact sequences `0 → W → V → T → 0` of representations of an
oriented graph on the graded vector spaces with parts `k ^ w i`, `k ^ (t i + w i)` and `k ^ t i`. It
consists of the representation on `V`, of the two homomorphisms, and of the representations that
they induce on `W` and on `T`. At every point of `S` the first homomorphism is injective and the
second one is surjective; since their composition is zero, the sequence is exact by dimensions.

See more: kashiwara-saito-geometric-crystal p.17 -/
@[ext]
structure RepSequence (t w : I → ℕ) (S : Scheme.{u}) where
  /-- The representation on `W`. -/
  sub : S ⟶ repSpace out inn k w
  /-- The representation on `V`. -/
  mid : S ⟶ repSpace out inn k (t + w)
  /-- The representation on `T`. -/
  quot : S ⟶ repSpace out inn k t
  /-- The homomorphism from `W` to `V`. -/
  inc (i : I) : Matrix (Fin ((t + w) i)) (Fin (w i)) Γ(S, ⊤)
  /-- The homomorphism from `V` to `T`. -/
  proj (i : I) : Matrix (Fin (t i)) (Fin ((t + w) i)) Γ(S, ⊤)
  sub_over : sub ≫ repSpace out inn k w ↘ Spec (.of k) =
    mid ≫ repSpace out inn k (t + w) ↘ Spec (.of k)
  quot_over : quot ≫ repSpace out inn k t ↘ Spec (.of k) =
    mid ≫ repSpace out inn k (t + w) ↘ Spec (.of k)
  mid_mul_inc (h : Ω) : pointMatrix mid h * inc (out h) = inc (inn h) * pointMatrix sub h
  proj_mul_mid (h : Ω) : proj (inn h) * pointMatrix mid h = pointMatrix quot h * proj (out h)
  proj_mul_inc (i : I) : proj i * inc i = 0
  injective (i : I) (s : S) :
    Function.Injective ((inc i).map (S.evaluation ⊤ s trivial)).mulVec
  surjective (i : I) (s : S) :
    Function.Surjective ((proj i).map (S.evaluation ⊤ s trivial)).mulVec

namespace RepSequence

variable {out inn k} {t w : I → ℕ} {S S' S'' : Scheme.{u}}

/-- The inverse image of a family of exact sequences along a morphism of schemes. -/
@[simps]
noncomputable def pullback (f : S' ⟶ S) (q : RepSequence out inn k t w S) :
    RepSequence out inn k t w S' where
  sub := f ≫ q.sub
  mid := f ≫ q.mid
  quot := f ≫ q.quot
  inc i := (q.inc i).map f.appTop
  proj i := (q.proj i).map f.appTop
  sub_over := by rw [Category.assoc, Category.assoc, q.sub_over]
  quot_over := by rw [Category.assoc, Category.assoc, q.quot_over]
  mid_mul_inc h := by
    rw [pointMatrix_comp, pointMatrix_comp, ← Matrix.map_mul, ← Matrix.map_mul, q.mid_mul_inc]
  proj_mul_mid h := by
    rw [pointMatrix_comp, pointMatrix_comp, ← Matrix.map_mul, ← Matrix.map_mul, q.proj_mul_mid]
  proj_mul_inc i := by
    rw [← Matrix.map_mul, q.proj_mul_inc, Matrix.map_zero _ (map_zero _)]
  injective i s := by
    rw [map_appTop_evaluation]
    exact (injective_mulVec_map_iff _ _).2 (q.injective i (f s))
  surjective i s := by
    rw [map_appTop_evaluation]
    exact (surjective_mulVec_map_iff _ _).2 (q.surjective i (f s))

/-- The inverse image of a family of exact sequences along the identity is the family itself. -/
theorem pullback_id (q : RepSequence out inn k t w S) : q.pullback (𝟙 S) = q := by
  ext1
  · exact Category.id_comp _
  · exact Category.id_comp _
  · exact Category.id_comp _
  · exact funext fun i => Matrix.ext fun a b => rfl
  · exact funext fun i => Matrix.ext fun a b => rfl

/-- The inverse image along a composition is the inverse image in two steps. -/
theorem pullback_comp (g : S'' ⟶ S') (f : S' ⟶ S) (q : RepSequence out inn k t w S) :
    q.pullback (g ≫ f) = (q.pullback f).pullback g := by
  ext1
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _
  · exact funext fun i => Matrix.ext fun a b => rfl
  · exact funext fun i => Matrix.ext fun a b => rfl

end RepSequence

/-- The functor of the families of exact sequences `0 → W → V → T → 0` of representations of an
oriented graph, where `W` and `T` have the parts `k ^ w i` and `k ^ t i`. -/
noncomputable def repSequenceFunctor (t w : I → ℕ) : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj S := RepSequence out inn k t w S.unop
  map f := ↾fun q => q.pullback f.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun q => q.pullback_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun q => q.pullback_comp g.unop f.unop

end ComparisonTheorems.GeometricCanonicalBasis
