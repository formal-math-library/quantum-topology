import Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.GrayCategory
import Canon.Models.EndBoolGray
import Canon.Models.DiagBoolGray

open CategoryTheory MonoidalCategory PivotalCategory Computad
open scoped TensorProduct DirectSum

noncomputable section

namespace GradedTuraevViroGrayCategorySanity

open GradedTuraevViro

variable {G : Type} [Group G]

/-- The computad `K_{D^G}` (a helper abbreviation). -/
abbrev KG (G : Type) [Group G] : Computad := (DefectData₃.ofGroup G).computad

/-- The surface letter `(g, +)` of `K_{D^G}`. -/
def surfaceEdge (g : G) : @Quiver.Hom (KG G).Obj (KG G).quiver PUnit.unit PUnit.unit :=
  ULift.up ⟨Sum.inr (g, 1), rfl, rfl⟩

/-- `G^A` has exactly one object. -/
theorem grayPre_subsingleton : Subsingleton (GrayPre G) ∧ Nonempty (GrayPre G) :=
  ⟨inferInstanceAs (Subsingleton PUnit), ⟨PUnit.unit⟩⟩

/-- The letter `(g, +)` reads `[(g, +)]`. -/
theorem pathLabels_fw (g : G) :
    pathLabels ((fw (K := KG G) (surfaceEdge g)).1 .nil) = [(g, true)] := by
  rfl

/-- The reversed letter `(g, +)‾` reads `[(g, -)]`: reversal flips the orientation sign. -/
theorem pathLabels_bw (g : G) :
    pathLabels ((bw (K := KG G) (surfaceEdge g)).1 .nil) = [(g, false)] := by
  rfl

variable {k : Type} [Field k] {C : Type} [Category.{0} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsSphericalFusion C k] {ι : Type} [Finite ι]
  (A : SphericalFusionGrading k C G ι)

omit [LeftRigidCategory C] [PivotalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsSphericalFusion C k] [Finite ι] in
/-- With no simple of degree `g`, the one-letter word `(g, +)` has no colouring. -/
theorem wordColoring_isEmpty (g : G) (h : ∀ i, A.deg i ≠ g) :
    IsEmpty (WordColoring A [(g, true)]) :=
  ⟨fun c => by
    obtain ⟨l, hl⟩ := c
    cases hl with
    | cons hi _ => exact h _ hi⟩

/-- The two legs of a cap `coev_e` on the surface letter `(g, +)` carry one colour: the colours
on its top word `(g, -)(g, +)` read the same both ways. -/
theorem cap_legs_same_colour (g : G)
    (c : (cellData (k := k) A (DoubleCell.coev (K := KG G) (surfaceEdge g))).Col) :
    (cellData (k := k) A (DoubleCell.coev (K := KG G) (surfaceEdge g))).tgt c =
      ((cellData (k := k) A (DoubleCell.coev (K := KG G) (surfaceEdge g))).tgt c).reverse :=
  c.2.2

/-- With no simple of degree `g`, `Hom_{G^A}(1, 1) = 0` on the identity of the word `(g, +)`. -/
theorem threeHom_id_subsingleton (g : G) (h : ∀ i, A.deg i ≠ g) :
    Subsingleton (ThreeHom A (Term.id (fw (K := KG G) (surfaceEdge g)))
      (Term.id (fw (K := KG G) (surfaceEdge g)))) := by
  have : IsEmpty (ThreeIndex A (Term.id (fw (K := KG G) (surfaceEdge g)))
      (Term.id (fw (K := KG G) (surfaceEdge g)))) :=
    ⟨fun c => by
      obtain ⟨l, hl⟩ := c.1.1
      exact (wordColoring_isEmpty A g h).false ⟨l, pathLabels_fw g ▸ hl⟩⟩
  unfold ThreeHom DirectSum
  infer_instance

open scoped Classical in
/-- A simple `x_i` of degree `g` makes `Hom_{G^A}(1, 1)` on the word `(g, +)` nonzero. -/
theorem threeHom_id_nontrivial (g : G) (i : ι) (hi : A.deg i = g) :
    Nontrivial (ThreeHom A (Term.id (fw (K := KG G) (surfaceEdge g)))
      (Term.id (fw (K := KG G) (surfaceEdge g)))) := by
  have hc : List.Forall₂ (fun i x => A.deg i = x.1) [i]
      (pathLabels ((fw (K := KG G) (surfaceEdge g)).1 .nil)) := by
    rw [pathLabels_fw]; exact .cons hi .nil
  refine ⟨⟨DirectSum.of _ ⟨(⟨[i], hc⟩, ⟨[i], hc⟩), rfl, rfl⟩ LinearMap.id, 0, fun h0 => ?_⟩⟩
  have h1 := DirectSum.of_injective
    (β := fun c : ThreeIndex A (Term.id (fw (K := KG G) (surfaceEdge g)))
      (Term.id (fw (K := KG G) (surfaceEdge g))) =>
        (colData A (Term.id (fw (K := KG G) (surfaceEdge g)))).space c.1.1 →ₗ[k]
          (colData A (Term.id (fw (K := KG G) (surfaceEdge g)))).space c.1.2) _
    (h0.trans (map_zero _).symm)
  have h2 := LinearMap.congr_fun h1 (show k from 1)
  exact (one_ne_zero : (1 : k) ≠ 0) h2

variable {a b : (DefectData₃.ofGroup G).computad.double.Obj}
  {f g : (DefectData₃.ofGroup G).computad.double.Hom1 a b}

open scoped Classical in
/-- Vertical composition on a diagonal block is composition of linear maps. -/
theorem vcomp_lof_diag {X : Term f g} (c : (colData A X).Col)
    (φ ψ : (colData A X).space c →ₗ[k] (colData A X).space c) :
    vcomp A (DirectSum.lof k (ThreeIndex A X X)
        (fun c => (colData A X).space c.1.1 →ₗ[k] (colData A X).space c.1.2) ⟨(c, c), rfl, rfl⟩ φ)
      (DirectSum.lof k (ThreeIndex A X X)
        (fun c => (colData A X).space c.1.1 →ₗ[k] (colData A X).space c.1.2) ⟨(c, c), rfl, rfl⟩ ψ) =
    DirectSum.lof k (ThreeIndex A X X)
      (fun c => (colData A X).space c.1.1 →ₗ[k] (colData A X).space c.1.2) ⟨(c, c), rfl, rfl⟩
        (φ ∘ₗ ψ) := by
  simp only [vcomp, DirectSum.toModule_lof, LinearMap.flip_apply, ↓reduceDIte, eqToHom_refl,
    ModuleCat.hom_id, LinearMap.compl₂_apply, LinearMap.compr₂_apply]
  rfl

open scoped Classical in
/-- Vertical composition of blocks whose colourings of the middle diagram `Y` disagree is `0`
(the off-diagonal entries of the block-matrix product). -/
theorem vcomp_lof_ne {X Y Z : Term f g} (q : ThreeIndex A Y Z) (p : ThreeIndex A X Y)
    (hpq : p.1.2 ≠ q.1.1) (ψ : (colData A Y).space q.1.1 →ₗ[k] (colData A Z).space q.1.2)
    (φ : (colData A X).space p.1.1 →ₗ[k] (colData A Y).space p.1.2) :
    vcomp A (DirectSum.lof k (ThreeIndex A Y Z)
        (fun c => (colData A Y).space c.1.1 →ₗ[k] (colData A Z).space c.1.2) q ψ)
      (DirectSum.lof k (ThreeIndex A X Y)
        (fun c => (colData A X).space c.1.1 →ₗ[k] (colData A Y).space c.1.2) p φ) = 0 := by
  simp only [vcomp, DirectSum.toModule_lof, LinearMap.flip_apply]
  rw [dif_neg hpq]
  rfl

open scoped Classical in
/-- Horizontal composition of two blocks whose middle colourings agree is the block of
`TensorProduct.map` of the two linear maps at the composite colourings. -/
theorem hcomp_lof {h : (DefectData₃.ofGroup G).computad.double.Hom1 a b} {X Y : Term f g}
    {X' Y' : Term g h} (i : ThreeIndex A X Y) (j : ThreeIndex A X' Y')
    (hm : (colData A X).tgt i.1.1 = (colData A X').src j.1.1 ∧
      (colData A Y).tgt i.1.2 = (colData A Y').src j.1.2)
    (φ : (colData A X).space i.1.1 →ₗ[k] (colData A Y).space i.1.2)
    (ψ : (colData A X').space j.1.1 →ₗ[k] (colData A Y').space j.1.2) :
    hcomp A (DirectSum.lof k (ThreeIndex A X Y)
        (fun c => (colData A X).space c.1.1 →ₗ[k] (colData A Y).space c.1.2) i φ)
      (DirectSum.lof k (ThreeIndex A X' Y')
        (fun c => (colData A X').space c.1.1 →ₗ[k] (colData A Y').space c.1.2) j ψ) =
    DirectSum.lof k (ThreeIndex A (.comp X X') (.comp Y Y'))
      (fun c => (colData A (.comp X X')).space c.1.1 →ₗ[k] (colData A (.comp Y Y')).space c.1.2)
      ⟨(⟨(i.1.1, j.1.1), hm.1⟩, ⟨(i.1.2, j.1.2), hm.2⟩), i.2.1, j.2.2⟩
      (TensorProduct.map φ ψ) := by
  simp only [hcomp, DirectSum.toModule_lof, LinearMap.flip_apply]
  rw [dif_pos hm]
  rfl

open scoped Classical in
/-- Horizontal composition of two blocks whose middle colourings disagree is `0`. -/
theorem hcomp_lof_ne {h : (DefectData₃.ofGroup G).computad.double.Hom1 a b} {X Y : Term f g}
    {X' Y' : Term g h} (i : ThreeIndex A X Y) (j : ThreeIndex A X' Y')
    (hm : ¬ ((colData A X).tgt i.1.1 = (colData A X').src j.1.1 ∧
      (colData A Y).tgt i.1.2 = (colData A Y').src j.1.2))
    (φ : (colData A X).space i.1.1 →ₗ[k] (colData A Y).space i.1.2)
    (ψ : (colData A X').space j.1.1 →ₗ[k] (colData A Y').space j.1.2) :
    hcomp A (DirectSum.lof k (ThreeIndex A X Y)
        (fun c => (colData A X).space c.1.1 →ₗ[k] (colData A Y).space c.1.2) i φ)
      (DirectSum.lof k (ThreeIndex A X' Y')
        (fun c => (colData A X').space c.1.1 →ₗ[k] (colData A Y').space c.1.2) j ψ) = 0 := by
  simp only [hcomp, DirectSum.toModule_lof, LinearMap.flip_apply]
  rw [dif_neg hm]
  rfl

/-- The tensorator is the symmetric flip `x ⊗ y ↦ y ⊗ x` on matching colourings. -/
theorem tensorator_tmul {c : (DefectData₃.ofGroup G).computad.double.Obj}
    {f' : (DefectData₃.ofGroup G).computad.double.Hom1 a b}
    {g g' : (DefectData₃.ofGroup G).computad.double.Hom1 b c} (X : Term f f') (Y : Term g g')
    (i : ThreeIndex A (.comp (.whiskerRight g X) (.whiskerLeft f' Y))
      (.comp (.whiskerLeft f Y) (.whiskerRight g' X)))
    (h : i.1.1.1.1.1 = i.1.2.1.2.1 ∧ i.1.1.1.2.2 = i.1.2.1.1.2) (hX : i.1.1.1.1.1 = i.1.2.1.2.1)
    (x : (colData A X).space i.1.1.1.1.1) (y : (colData A Y).space i.1.1.1.2.2) :
    tensorator A X Y i (x ⊗ₜ[k] y) =
      (eqToHom (congrArg (colData A Y).space h.2)).hom y ⊗ₜ[k]
        (eqToHom (congrArg (colData A X).space hX)).hom x := by
  rw [tensorator, dif_pos h]
  rfl

/-- The block of the tensorator is `0` off the matching colourings (the colourings of `X`, resp.
`Y`, on the two sides differ). -/
theorem tensorator_eq_zero {c : (DefectData₃.ofGroup G).computad.double.Obj}
    {f' : (DefectData₃.ofGroup G).computad.double.Hom1 a b}
    {g g' : (DefectData₃.ofGroup G).computad.double.Hom1 b c} (X : Term f f') (Y : Term g g')
    (i : ThreeIndex A (.comp (.whiskerRight g X) (.whiskerLeft f' Y))
      (.comp (.whiskerLeft f Y) (.whiskerRight g' X)))
    (h : ¬ (i.1.1.1.1.1 = i.1.2.1.2.1 ∧ i.1.1.1.2.2 = i.1.2.1.1.2)) :
    tensorator A X Y i = 0 := by
  rw [tensorator, dif_neg h]

/-- On the identity of the one-letter word `(g, +)` (no vertex), the loop `ev ∘ coev` of the block
at any colouring is `1`: the block is the line `k`. -/
theorem evalMap_coevalMap_id (g : G)
    (c : (colData A (Term.id (fw (K := KG G) (surfaceEdge g)))).Col)
    [FiniteDimensional k ((colData A (Term.id (fw (K := KG G) (surfaceEdge g)))).space c)] :
    evalMap A (Term.id (fw (K := KG G) (surfaceEdge g))) c
      (coevalMap A (Term.id (fw (K := KG G) (surfaceEdge g))) c 1) = 1 := by
  rw [show coevalMap A (Term.id (fw (K := KG G) (surfaceEdge g))) c = coevaluation k _ from rfl,
    coevaluation_apply_one, map_sum]
  simp only [evalMap, contractRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h1 : Module.finrank k ((colData A (Term.id (fw (K := KG G) (surfaceEdge g)))).space c) =
      1 := Module.finrank_self k
  have h2 := Module.finrank_eq_card_basis
    (Module.Basis.ofVectorSpace k ((colData A (Term.id (fw (K := KG G) (surfaceEdge g)))).space c))
  rw [← h2, h1, Nat.cast_one]

open scoped Classical in
/-- `ev` on the identity of the one-letter word `(g, +)` has a nonzero block exactly when `A` has a
simple of degree `g`; with none, the word has no colouring and `ev` is the empty family. -/
theorem exists_evalMap_id_ne_zero_iff (g : G) :
    (∃ c, evalMap A (Term.id (fw (K := KG G) (surfaceEdge g))) c ≠ 0) ↔ ∃ i, A.deg i = g := by
  constructor
  · rintro ⟨⟨l, hl⟩, -⟩
    by_contra hne
    simp only [not_exists] at hne
    exact (wordColoring_isEmpty A g hne).false ⟨l, pathLabels_fw g ▸ hl⟩
  · rintro ⟨i, hi⟩
    have hc : List.Forall₂ (fun i x => A.deg i = x.1) [i]
        (pathLabels ((fw (K := KG G) (surfaceEdge g)).1 .nil)) := by
      rw [pathLabels_fw]; exact .cons hi .nil
    refine ⟨⟨[i], hc⟩, fun h0 => ?_⟩
    have h1 := LinearMap.congr_fun h0 ((1 : k) ⊗ₜ[k] (LinearMap.id : Module.Dual k k))
    simp only [evalMap, LinearMap.zero_apply] at h1
    exact one_ne_zero h1

/-- The top word of a cap `coev_e` is `f · f*`: the reversed letter `f` followed by its reversed
word, so that the palindrome condition on its colours puts one colour on one bent 2-stratum. -/
theorem pathLabels_coev_eq_append_invRev {a b : (KG G).Obj} (e : a ⟶ b) :
    pathLabels (G := G) (a := b) (b := b) (Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil
      (Sum.inr e : (b ⟶ a) ⊕ (a ⟶ b))) (Sum.inl e : (a ⟶ b) ⊕ (b ⟶ a))) =
    pathLabels (G := G) (a := b) (b := a)
        (Quiver.Path.cons Quiver.Path.nil (Sum.inr e : (b ⟶ a) ⊕ (a ⟶ b))) ++
      FreeGroup.invRev (pathLabels (G := G) (a := b) (b := a)
        (Quiver.Path.cons Quiver.Path.nil (Sum.inr e : (b ⟶ a) ⊕ (a ⟶ b)))) := by
  obtain ⟨⟨x, hx⟩⟩ := e
  cases x with
  | inl x => rfl
  | inr y =>
    obtain ⟨g, s⟩ := y
    rcases Int.units_eq_one_or s with rfl | rfl <;> rfl

omit [IsSphericalFusion C k] [Finite ι] in
/-- Dictionary: the block `evalMap : V ⊗ V* → k` is Mathlib's `contractLeft : V* ⊗ V → k` after
the flip. -/
theorem evalMap_eq_contractLeft_comp_comm (X : Term f g) (c : (colData A X).Col) :
    evalMap A X c = contractLeft k ((colData A X).space c) ∘ₗ
      (TensorProduct.comm k ((colData A X).space c)
        (Module.Dual k ((colData A X).space c))).toLinearMap := by
  refine TensorProduct.ext' fun v φ => ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, contractLeft_apply]
  exact contractRight_apply φ v

omit [IsSphericalFusion C k] [Finite ι] in
/-- Zigzag on `V = ⊗_j H_c(X_j)`: with the flipped coevaluation `k → V* ⊗ V`,
`(evalMap ⊗ 1) ∘ α⁻¹ ∘ (1 ⊗ flip ∘ coevalMap) = 1` up to unitors. -/
theorem evalMap_rTensor_comp_coevalMap_lTensor (X : Term f g) (c : (colData A X).Col)
    [FiniteDimensional k ((colData A X).space c)] :
    (evalMap A X c).rTensor ((colData A X).space c) ∘ₗ
        (TensorProduct.assoc k ((colData A X).space c) (Module.Dual k ((colData A X).space c))
          ((colData A X).space c)).symm.toLinearMap ∘ₗ
          ((TensorProduct.comm k ((colData A X).space c)
            (Module.Dual k ((colData A X).space c))).toLinearMap ∘ₗ
            coevalMap A X c).lTensor ((colData A X).space c) =
      (TensorProduct.lid k ((colData A X).space c)).symm.toLinearMap ∘ₗ
        (TensorProduct.rid k ((colData A X).space c)).toLinearMap := by
  classical
  apply TensorProduct.ext
  apply (Module.Basis.ofVectorSpace k ((colData A X).space c)).ext; intro j
  apply LinearMap.ext_ring
  rw [LinearMap.compr₂ₛₗ_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.rid_tmul, one_smul, TensorProduct.lid_symm_apply]
  simp only [LinearMap.lTensor_tmul, coevalMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coevaluation_apply_one, map_sum, TensorProduct.comm_tmul]
  rw [TensorProduct.tmul_sum, map_sum]
  simp only [TensorProduct.assoc_symm_tmul, map_sum, LinearMap.rTensor_tmul, evalMap,
    contractRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    TensorProduct.ite_tmul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

omit [IsSphericalFusion C k] [Finite ι] in
/-- Zigzag on `V*`: `(1 ⊗ evalMap) ∘ α ∘ (flip ∘ coevalMap ⊗ 1) = 1` up to unitors. -/
theorem evalMap_lTensor_comp_coevalMap_rTensor (X : Term f g) (c : (colData A X).Col)
    [FiniteDimensional k ((colData A X).space c)] :
    (evalMap A X c).lTensor (Module.Dual k ((colData A X).space c)) ∘ₗ
        (TensorProduct.assoc k (Module.Dual k ((colData A X).space c)) ((colData A X).space c)
          (Module.Dual k ((colData A X).space c))).toLinearMap ∘ₗ
          ((TensorProduct.comm k ((colData A X).space c)
            (Module.Dual k ((colData A X).space c))).toLinearMap ∘ₗ
            coevalMap A X c).rTensor (Module.Dual k ((colData A X).space c)) =
      (TensorProduct.rid k (Module.Dual k ((colData A X).space c))).symm.toLinearMap ∘ₗ
        (TensorProduct.lid k (Module.Dual k ((colData A X).space c))).toLinearMap := by
  classical
  apply TensorProduct.ext
  apply LinearMap.ext_ring
  apply (Module.Basis.ofVectorSpace k ((colData A X).space c)).dualBasis.ext; intro j
  rw [LinearMap.compr₂ₛₗ_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [TensorProduct.lid_tmul, one_smul, TensorProduct.rid_symm_apply]
  simp only [LinearMap.rTensor_tmul, coevalMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coevaluation_apply_one, map_sum, TensorProduct.comm_tmul]
  rw [TensorProduct.sum_tmul, map_sum]
  simp only [TensorProduct.assoc_tmul, map_sum, LinearMap.lTensor_tmul, evalMap,
    contractRight_apply, Module.Basis.coe_dualBasis, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, TensorProduct.tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end GradedTuraevViroGrayCategorySanity

namespace GrayCategoryCubeSanity

open CategoryTheory.GrayCategory

variable (𝒢 : GrayCategory.{0, 0, 0, 0}) (k : Type) [Field k]
  [∀ a b (f g : 𝒢.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : 𝒢.Hom a b), Linear k (f ⟶ g)]

/-- `evalG` of the empty disjoint union of cubes is `k`: dimension one. -/
theorem finrank_evalObj_nil : Module.finrank k (EvalObj 𝒢 k []) = 1 := by
  have : IsEmpty (Fin ([] : List 𝒢.Cube).length) := inferInstanceAs (IsEmpty (Fin 0))
  rw [(PiTensorProduct.isEmptyEquiv (Fin ([] : List 𝒢.Cube).length)).finrank_eq,
    Module.finrank_self]

/-- A decorated cube is exactly a pair of parallel 2-morphisms: reading off `(a, b, f, g, sX, tX)`
is a bijection onto the Σ-type of parallel pairs. -/
theorem cube_equiv_parallel :
    Function.Bijective fun X : 𝒢.Cube =>
      (⟨X.a, X.b, X.f, X.g, X.bottom, X.top⟩ :
        Σ (a b : 𝒢.Obj) (f g : 𝒢.Hom a b), (f ⟶ g) × (f ⟶ g)) :=
  (Equiv.mk (fun X : 𝒢.Cube =>
      (⟨X.a, X.b, X.f, X.g, X.bottom, X.top⟩ :
        Σ (a b : 𝒢.Obj) (f g : 𝒢.Hom a b), (f ⟶ g) × (f ⟶ g)))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)).bijective

/-- Degenerate case: a Gray category with no object has no decorated cube. -/
theorem isEmpty_cube_of_isEmpty_obj (h : IsEmpty 𝒢.Obj) : IsEmpty 𝒢.Cube :=
  ⟨fun X => h.false X.a⟩

/-- `evalG` of a single cube `X` is its space of 3-morphisms `G(sX, tX)`. -/
theorem nonempty_evalObj_singleton_equiv (X : 𝒢.Cube) :
    Nonempty (EvalObj 𝒢 k [X] ≃ₗ[k] (X.bottom ⟶ X.top)) :=
  haveI : Subsingleton (Fin [X].length) := inferInstanceAs (Subsingleton (Fin 1))
  ⟨PiTensorProduct.subsingletonEquiv (0 : Fin [X].length)⟩

end GrayCategoryCubeSanity

namespace GradedTuraevViroGrayCategorySanity

open GradedTuraevViro EndBoolGray

/-- Degenerate: colouring data with no colouring at all (the data of a diagram whose words admit
no colouring, as in `wordColoring_isEmpty`). -/
def emptyColData : ColData (ZMod 4) ℚ where
  Col := PEmpty
  src _ := []
  tgt _ := []
  space _ := ModuleCat.of ℚ ℚ

/-- A hand-written table (not `colData A X`; no grading `A` is constructed), meant as the
colouring data of a 2-morphism `X` with one 1-stratum (a vertex of the planar diagram) between
the one-letter words `[(1̄, +)]` (bottom) and
`[(1̄, +)]` (top) in `G^A`, for `A = Vec_{ℤ/4}` (simples `δ_i`, `i ∈ ℤ/4`) graded over `G = ℤ/2`
by parity. No such `A` is built here and no comparison with `colData` is proved. Intended
reading (not proved here): the colourings are the pairs `(i, j)` of odd simples, `i` on the
bottom letter and `j` on the top letter; the vertex space is
`H_c(X) = Hom(1, δ_j ⊗ δ_i*) = Hom(δ_0, δ_{j-i})`, the line `ℚ` when `i = j` and `0` otherwise.
The source prints no such example, and it works over `ℂ` rather than `ℚ`.
The definition followed is Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs,
§4.3.1, eq. (4.14), p. 52, where the colourings of such a 2-morphism and the space `H_c`
assigned to it are defined. -/
def vertexColData : ColData (ZMod 4) ℚ where
  Col := VertexCol
  src p := [p.1.1]
  tgt p := [p.1.2]
  space p := ModuleCat.of ℚ (Fin (if p.1.1 = p.1.2 then 1 else 0) → ℚ)

/-- The vertex of `vertexColData` has four colourings. -/
theorem card_vertexCol : Nat.card vertexColData.Col = 4 :=
  EndBoolGray.card_vertexCol

/-- Identification: a colouring of `vertexColData` is read off from its bottom and top colours
(the colouring of the single 2-stratum on each side). -/
theorem vertexColData_col_ext (p q : vertexColData.Col)
    (hs : vertexColData.src p = vertexColData.src q)
    (ht : vertexColData.tgt p = vertexColData.tgt q) : p = q :=
  Subtype.ext (Prod.ext (List.head_eq_of_cons_eq hs) (List.head_eq_of_cons_eq ht))

/-- The vertex space of `vertexColData` at the colouring `(1, 1)` is a line. -/
theorem finrank_vertexColData_one_one :
    Module.finrank ℚ (vertexColData.space ⟨(1, 1), by decide, by decide⟩) = 1 := by
  change Module.finrank ℚ (Fin (if (1 : ZMod 4) = 1 then 1 else 0) → ℚ) = 1
  rw [if_pos rfl, Module.finrank_fin_fun]

/-- The vertex space of `vertexColData` at the colouring `(1, 3)` is zero. -/
theorem finrank_vertexColData_one_three :
    Module.finrank ℚ (vertexColData.space ⟨(1, 3), by decide, by decide⟩) = 0 := by
  change Module.finrank ℚ (Fin (if (1 : ZMod 4) = 3 then 1 else 0) → ℚ) = 0
  rw [if_neg (by decide), Module.finrank_fin_fun]

/-- The `space` field of `vertexColData` read back as written (no `Hom_A` is computed): nonzero
exactly at the colourings with equal bottom and top colour. That this is `Hom(δ_0, δ_{j-i})` is
not proved here. -/
theorem vertexColData_space_nontrivial_iff (p : vertexColData.Col) :
    Nontrivial (vertexColData.space p) ↔ p.1.1 = p.1.2 := by
  change Nontrivial (Fin (if p.1.1 = p.1.2 then 1 else 0) → ℚ) ↔ _
  split_ifs with h
  · exact iff_of_true inferInstance h
  · refine iff_of_false (fun hn => ?_) h
    obtain ⟨x, y, hxy⟩ := hn
    exact hxy (funext fun i => i.elim0)

/-- Separation from the degenerate term: `vertexColData` has colourings, `emptyColData` has none,
and the vertex spaces of `vertexColData` are not all of one dimension. -/
theorem vertexColData_separation :
    Nonempty vertexColData.Col ∧ IsEmpty emptyColData.Col ∧
      Module.finrank ℚ (vertexColData.space ⟨(1, 1), by decide, by decide⟩) ≠
        Module.finrank ℚ (vertexColData.space ⟨(1, 3), by decide, by decide⟩) := by
  refine ⟨⟨⟨(1, 1), by decide, by decide⟩⟩, inferInstanceAs (IsEmpty PEmpty), ?_⟩
  rw [finrank_vertexColData_one_one, finrank_vertexColData_one_three]
  exact one_ne_zero

end GradedTuraevViroGrayCategorySanity

namespace GrayCategoryCubeSanity

open CategoryTheory.GrayCategory
open scoped EndBoolGray

/-- Degenerate: the cube of `endGray ℚ` with the same 2-morphism `not` on both faces. -/
def cubeNegNeg : Cube EndBoolGray.endGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := EndBoolGray.notCell
  top := EndBoolGray.notCell

/-- Degenerate (parallelism cannot fail, all 2-morphisms are isomorphic, `evalG` is constant;
`endGray ℚ` is codiscrete in 3-morphisms and is not the source's `T_Z` or `G^A`; no duals are
given here).
A decorated cube boundary of the linear Gray category `endGray ℚ` (one object,
one 1-morphism, the endomaps of `Bool` as 2-morphisms, every space of 3-morphisms `ℚ`) with
bottom face the 2-morphism `not` and top face the 2-morphism `const true`.
The notion of decorated cube boundary follows Carqueville–Meusburger–Schaumann,
3-dimensional defect TQFTs, Remark 3.14, p. 42: a pair of parallel 2-morphisms between
the same 1-morphisms, forming the bottom and top faces. -/
def cubeNotTrue : Cube EndBoolGray.endGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := EndBoolGray.notCell
  top := EndBoolGray.trueCell

/-- The two faces of `cubeNotTrue` are different 2-morphisms. -/
theorem cubeNotTrue_bottom_ne_top :
    (cubeNotTrue.bottom : EndBoolGray.EndHom ℚ).toFun ≠
      (cubeNotTrue.top : EndBoolGray.EndHom ℚ).toFun :=
  EndBoolGray.notCell_ne_trueCell

/-- Read-out, true of every cube of `endGray ℚ` (also of `cubeNegNeg`): `EvalObj` of a one-cube
list has dimension 1, so `evalG` of `cubeNotTrue` is a line. It separates nothing. -/
theorem finrank_evalObj_cubeNotTrue :
    Module.finrank ℚ (EvalObj EndBoolGray.endGrayQ ℚ [cubeNotTrue]) = 1 := by
  obtain ⟨e⟩ := nonempty_evalObj_singleton_equiv EndBoolGray.endGrayQ ℚ cubeNotTrue
  rw [e.finrank_eq]
  exact Module.finrank_self ℚ

/-- Two cubes of the same degenerate Gray category differ: the
faces of `cubeNegNeg` agree, those of
`cubeNotTrue` do not, so the two cubes differ. -/
theorem cubeNotTrue_ne_cubeNotNot :
    cubeNegNeg.bottom = cubeNegNeg.top ∧ cubeNotTrue ≠ cubeNegNeg := by
  refine ⟨rfl, fun h => cubeNotTrue_bottom_ne_top ?_⟩
  rw [h]
  rfl

/-- No cube of `endGray ℚ` has a space `evalG` of another dimension than that of `cubeNotTrue`:
the separation `cubeNotNotDiag_separation` fails at `cubeNotTrue`. -/
theorem cubeNotTrue_not_separated :
    ¬ ∃ Y : Cube EndBoolGray.endGrayQ,
      Module.finrank ℚ (EvalObj EndBoolGray.endGrayQ ℚ [Y]) ≠
        Module.finrank ℚ (EvalObj EndBoolGray.endGrayQ ℚ [cubeNotTrue]) := by
  rintro ⟨Y, hY⟩
  apply hY
  obtain ⟨e⟩ := nonempty_evalObj_singleton_equiv EndBoolGray.endGrayQ ℚ Y
  rw [e.finrank_eq, finrank_evalObj_cubeNotTrue]
  exact Module.finrank_self ℚ

end GrayCategoryCubeSanity

namespace GrayCategoryCubeSanity

open CategoryTheory.GrayCategory
open scoped DiagBoolGray

/-- The decorated cube boundary of the linear Gray category `diagGray ℚ` (one object, one
1-morphism, the maps `id` and `not` of `Bool` as 2-morphisms, the space of 3-morphisms `X ⇛ Y` the
line `ℚ` when `X = Y` and `0` otherwise) with both faces the 2-morphism `not`.
`diagGray ℚ` is not the source's `T_Z` or `G^A`, and no duals are constructed; parallelism cannot
fail (`a`, `b`, `f`, `g` are one-point), and the two faces agree, as in `cubeNegNeg`.
The notion of decorated cube boundary follows Carqueville–Meusburger–Schaumann,
3-dimensional defect TQFTs, Remark 3.14, p. 42: a pair of parallel 2-morphisms between
the same 1-morphisms, forming the bottom and top faces. -/
def cubeNotNotDiag : Cube DiagBoolGray.diagGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := DiagBoolGray.notFlip
  top := DiagBoolGray.notFlip

/-- The cube of `diagGray ℚ` parallel to `cubeNotNotDiag` with bottom face `not` and top face
`id`. -/
def cubeNotIdDiag : Cube DiagBoolGray.diagGrayQ where
  a := PUnit.unit
  b := PUnit.unit
  f := ⟨⟩
  g := ⟨⟩
  bottom := DiagBoolGray.notFlip
  top := DiagBoolGray.idFlip

/-- Identification: `evalG` of a single cube of `diagGray ℚ` whose faces agree is a line. -/
theorem finrank_evalObj_diag_of_eq (X : Cube DiagBoolGray.diagGrayQ) (h : X.bottom = X.top) :
    Module.finrank ℚ (EvalObj DiagBoolGray.diagGrayQ ℚ [X]) = 1 := by
  obtain ⟨e⟩ := nonempty_evalObj_singleton_equiv DiagBoolGray.diagGrayQ ℚ X
  rw [e.finrank_eq]
  exact DiagBoolGray.finrank_hom_of_eq ℚ h

/-- Identification: `evalG` of a single cube of `diagGray ℚ` whose faces differ is `0`. -/
theorem finrank_evalObj_diag_of_ne (X : Cube DiagBoolGray.diagGrayQ) (h : X.bottom ≠ X.top) :
    Module.finrank ℚ (EvalObj DiagBoolGray.diagGrayQ ℚ [X]) = 0 := by
  obtain ⟨e⟩ := nonempty_evalObj_singleton_equiv DiagBoolGray.diagGrayQ ℚ X
  rw [e.finrank_eq]
  exact DiagBoolGray.finrank_hom_of_ne ℚ h

/-- `EvalObj` of `[cubeNotNotDiag]` has dimension 1. -/
theorem finrank_evalObj_cubeNotNotDiag :
    Module.finrank ℚ (EvalObj DiagBoolGray.diagGrayQ ℚ [cubeNotNotDiag]) = 1 :=
  finrank_evalObj_diag_of_eq cubeNotNotDiag rfl

/-- `evalG` of the parallel cube `cubeNotIdDiag` is `0`. -/
theorem finrank_evalObj_cubeNotIdDiag :
    Module.finrank ℚ (EvalObj DiagBoolGray.diagGrayQ ℚ [cubeNotIdDiag]) = 0 :=
  finrank_evalObj_diag_of_ne cubeNotIdDiag DiagBoolGray.notFlip_ne_idFlip

/-- Every 2-morphism of `diagGray k` (an endomap of `Bool` commuting with `not`) is the identity
or `not`, pointwise. -/
theorem diagGray_flipHom_eq_id_or_not {k : Type} (X : DiagBoolGray.FlipHom k) :
    (∀ b, X.toFun b = b) ∨ ∀ b, X.toFun b = !b := by
  have hX := X.apply_true
  cases h : X.toFun false
  · refine Or.inl fun b => ?_
    cases b
    · exact h
    · rw [hX, h]
      rfl
  · refine Or.inr fun b => ?_
    cases b
    · exact h
    · rw [hX, h]

/-- Every two cubes of `diagGray ℚ` have the same objects `a`, `b` and the same 1-morphisms
`f`, `g`: parallelism of cubes is no condition there. -/
theorem diagGray_cube_parallel_idle (X Y : Cube DiagBoolGray.diagGrayQ) :
    X.a = Y.a ∧ X.b = Y.b ∧ X.f = Y.f ∧ X.g = Y.g :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Separation: some cube of `diagGray ℚ`, parallel to `cubeNotNotDiag`, has a space `evalG` of
another dimension; at `cubeNotTrue` this fails (`cubeNotTrue_not_separated`). Only the dimension
conjunct can fail: every two cubes of `diagGray ℚ` are parallel (`diagGray_cube_parallel_idle`). -/
theorem cubeNotNotDiag_separation :
    ∃ Y : Cube DiagBoolGray.diagGrayQ, Y.f = cubeNotNotDiag.f ∧ Y.g = cubeNotNotDiag.g ∧
      Module.finrank ℚ (EvalObj DiagBoolGray.diagGrayQ ℚ [Y]) ≠
        Module.finrank ℚ (EvalObj DiagBoolGray.diagGrayQ ℚ [cubeNotNotDiag]) := by
  refine ⟨cubeNotIdDiag, rfl, rfl, ?_⟩
  rw [finrank_evalObj_cubeNotIdDiag, finrank_evalObj_cubeNotNotDiag]
  exact zero_ne_one

end GrayCategoryCubeSanity

