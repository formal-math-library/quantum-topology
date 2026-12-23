import Canon.AlgebraicTopology.KTheory.DiscreteRing

open CategoryTheory MonoidalCategory Matrix Module Opposite FinBasedSet SSet.SymmetricSpectrum
  PermutativeCategory

namespace DiscreteRingSanity

/-- `Gl(R)` has no morphism `0 → 1`: the invertible `0 × 1` matrix over the zero ring is excluded.
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem gl_zero_ring_no_hom_zero_one (f : (⟨0⟩ : BlockCategory PUnit) ⟶ ⟨1⟩) :
    ¬ GLCategory.prop PUnit f := fun h => absurd h.2 (by decide)

/-- Over the zero ring the `0 × 1` matrix IS invertible in the ambient matrix category, so the
`n = m` condition of `Gl(R)` is not redundant.
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem zero_ring_isIso_zero_one (f : (⟨0⟩ : BlockCategory PUnit) ⟶ ⟨1⟩) : IsIso f :=
  ⟨⟨(0 : Matrix (Fin 1) (Fin 0) PUnit), Matrix.ext fun i _ => i.elim0,
    Matrix.ext fun _ _ => rfl⟩⟩

/-- The block sum of identity matrices is the identity: `1₁ ⊕ 1₂ = 1₃` over `ℤ`.
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_one_one :
    blockSum (1 : Matrix (Fin 1) (Fin 1) ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [blockSum, fromBlocks_one, submatrix_one_equiv]

/-- The symmetry `τ_{1,1}` of `Gl(ℤ)` is the transposition matrix `[[0, 1], [1, 0]]`.
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem shuffle_one_one :
    (BlockCategory.shuffle ℤ ⟨1⟩ ⟨1⟩ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 1, 0] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Characterisation 1 of `Gl(R)`: `End_{Gl(R)}(n) ≃ GLₙ(R)`.
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem glEnd_equiv_generalLinearGroup (R : Type) [Ring R] (n : ℕ) :
    Nonempty (((⟨⟨n⟩⟩ : GLCategory R) ⟶ ⟨⟨n⟩⟩) ≃ GL (Fin n) R) :=
  ⟨{ toFun f := have := f.property.1
        ⟨f.hom, inv f.hom, IsIso.hom_inv_id f.hom, IsIso.inv_hom_id f.hom⟩
     invFun g := ⟨g.1, ⟨⟨g.inv, g.mul_inv, g.inv_mul⟩⟩, rfl⟩
     left_inv _ := rfl
     right_inv _ := Units.ext rfl }⟩

/-- The object `(1, 0)` of `P(ℤ)`. -/
abbrev p10 : Idempotents.Karoubi (BlockCategory ℤ) :=
  ⟨⟨1⟩, (0 : Matrix (Fin 1) (Fin 1) ℤ), Matrix.ext fun _ _ => rfl⟩

/-- The object `(0, 1)` of `P(ℤ)`. -/
abbrev p01 : Idempotents.Karoubi (BlockCategory ℤ) :=
  ⟨⟨0⟩, (1 : Matrix (Fin 0) (Fin 0) ℤ), Matrix.ext fun i _ => i.elim0⟩

/-- The object `(1, 1)` of `P(ℤ)`. -/
abbrev p11 : Idempotents.Karoubi (BlockCategory ℤ) :=
  ⟨⟨1⟩, (1 : Matrix (Fin 1) (Fin 1) ℤ), Matrix.mul_one _⟩

/-- In `P(ℤ)`, `(1, 0) ≅ (0, 1)`: both have image the zero module, although `1 ≠ 0`.
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem idempotent_zero_hom :
    Nonempty ((⟨p10⟩ : IdempotentCategory ℤ) ⟶ ⟨p01⟩) := by
  let f : p10 ⟶ p01 := ⟨(0 : Matrix (Fin 1) (Fin 0) ℤ), Matrix.ext fun _ j => j.elim0⟩
  let g : p01 ⟶ p10 := ⟨(0 : Matrix (Fin 0) (Fin 1) ℤ), Matrix.ext fun i _ => i.elim0⟩
  exact ⟨⟨f, ⟨g, Idempotents.Karoubi.hom_ext _ _ (Matrix.ext fun _ _ => rfl),
    Idempotents.Karoubi.hom_ext _ _ (Matrix.ext fun (i : Fin 0) _ => i.elim0)⟩⟩⟩

/-- In `P(ℤ)`, `(1, 1)` (the free module `ℤ`) is not isomorphic to `(0, 1)` (the zero module).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem idempotent_no_hom_one_zero : IsEmpty ((⟨p11⟩ : IdempotentCategory ℤ) ⟶ ⟨p01⟩) :=
  ⟨fun f => by
    obtain ⟨g, hfg, -⟩ := f.property.out
    have h : BlockCategory.toMatrix (f.hom ≫ g).f 0 0 =
        BlockCategory.toMatrix (𝟙 p11 : p11 ⟶ p11).f 0 0 := by rw [hfg]
    rw [Idempotents.Karoubi.comp_f, BlockCategory.toMatrix_comp, Idempotents.Karoubi.id_f] at h
    simp [Matrix.mul_apply, BlockCategory.toMatrix] at h⟩

/-- The row-space functor sends `(1, 0)` to the zero module.
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem rowSpace_p10_subsingleton : Subsingleton (BlockCategory.rowSpace p10) :=
  ⟨fun a b => by
    obtain ⟨y, hy⟩ := a.2
    obtain ⟨z, hz⟩ := b.2
    apply Subtype.ext
    rw [← hy, ← hz]
    simp [BlockCategory.toMatrix]⟩

/-- The row-space functor on `P(ℤ)` sends `(1, 1)` to all of `ℤ¹`, and `(1, 0)` to a module
with a single element: `im P` is the module `P` encodes.
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem rowSpace_p11_top : BlockCategory.rowSpace p11 = ⊤ :=
  eq_top_iff.2 fun x _ => ⟨x, by
    change x ᵥ* (1 : Matrix (Fin 1) (Fin 1) ℤ) = x
    rw [vecMul_one]⟩

/-- The row-space functor `P(ℤ) ⥤ Core (ModuleCat ℤ)` sends `(1, 0)` to the zero module.
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem idempotentRowSpace_p10 :
    Subsingleton ((IdempotentCategory.rowSpace ℤ).obj ⟨p10⟩).of :=
  rowSpace_p10_subsingleton

section PointDiagram

variable {C : Type} [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [PermutativeCategory C]

/-- In a permutative category a symmetry with a unit factor is an identity. -/
theorem braiding_eq_eqToHom_left {a b : C} (ha : a = 𝟙_ C) :
    (β_ a b).hom = eqToHom (by rw [ha, unit_tensor, tensor_unit]) := by
  subst ha
  have h := braiding_rightUnitor b
  rw [rightUnitor_hom, leftUnitor_hom] at h
  rw [← cancel_mono (eqToHom (tensor_unit b)), h, eqToHom_trans]

/-- In a permutative category a symmetry with a unit factor is an identity. -/
theorem braiding_eq_eqToHom_right {a b : C} (hb : b = 𝟙_ C) :
    (β_ a b).hom = eqToHom (by rw [hb, unit_tensor, tensor_unit]) := by
  subst hb
  have h := braiding_leftUnitor a
  rw [rightUnitor_hom, leftUnitor_hom] at h
  rw [← cancel_mono (eqToHom (unit_tensor a)), h, eqToHom_trans]

open Classical in
/-- Over a based set with one non-base point, the sum diagram of an object `c`:
`X_∅ = 0`, `X_S = c` otherwise, every `ρ` an identity. -/
noncomputable def pointDiagram (A : FinBasedSet)
    (hA : ∀ S T : Index A, Disjoint S.1 T.1 → S.1 = ∅ ∨ T.1 = ∅) (c : C) : SumDiagram C A where
  X S := if S.1 = ∅ then 𝟙_ C else c
  ρ S T h := eqToIso (by
    rcases hA S T h with hS | hT
    · have : S.union T = T := Subtype.ext (by simp [Index.union, hS])
      rw [if_pos hS, unit_tensor, this]
    · have : S.union T = S := Subtype.ext (by simp [Index.union, hT])
      rw [if_pos hT, tensor_unit, this])
  X_empty := if_pos rfl
  ρ_empty _ _ := by
    rw [eqToIso.hom, PermutativeCategory.rightUnitor_hom]
    erw [whiskerLeft_eqToHom]
    simp only [eqToHom_trans]
  ρ_comm S T h := by
    rcases hA S T h with hS | hT
    · rw [braiding_eq_eqToHom_left (if_pos hS)]; simp only [eqToIso.hom, eqToHom_trans]
    · rw [braiding_eq_eqToHom_right (if_pos hT)]; simp only [eqToIso.hom, eqToHom_trans]
  ρ_assoc _ _ _ _ _ _ _ := by
    simp only [eqToIso.hom, PermutativeCategory.associator_hom, whiskerLeft_eqToHom,
      eqToHom_whiskerRight, eqToHom_trans]

/-- `S⁰ₖ = 1₊` has one non-base point in every simplicial degree. -/
theorem sphereZero_index (k : SimplexCategoryᵒᵖ) (S T : Index ((sphereFinBased 0).obj k))
    (h : Disjoint S.1 T.1) : S.1 = ∅ ∨ T.1 = ∅ := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.2 hc.1
  obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.2 hc.2
  obtain _ | s := s
  · exact S.2 hs
  obtain _ | t := t
  · exact T.2 ht
  have hst : s = t := Subtype.ext (funext fun i => i.elim0)
  subst hst
  exact Set.disjoint_left.1 h hs ht

/-- Whiskering on the left by an object equal to the unit is the identity. -/
theorem whiskerLeft_of_eq_unit {u : C} (e : u = 𝟙_ C) {a b : C} (g : a ⟶ b) :
    u ◁ g = eqToHom (by rw [e, unit_tensor]) ≫ g ≫ eqToHom (by rw [e, unit_tensor]) := by
  subst e
  have hinv : (λ_ b).inv = eqToHom (unit_tensor b).symm := by
    rw [← cancel_epi (λ_ b).hom, Iso.hom_inv_id, leftUnitor_hom, eqToHom_trans, eqToHom_refl]
  rw [id_whiskerLeft, leftUnitor_hom, hinv]

/-- Whiskering on the right by an object equal to the unit is the identity. -/
theorem whiskerRight_of_eq_unit {u : C} (e : u = 𝟙_ C) {a b : C} (g : a ⟶ b) :
    g ▷ u = eqToHom (by rw [e, tensor_unit]) ≫ g ≫ eqToHom (by rw [e, tensor_unit]) := by
  subst e
  have hinv : (ρ_ b).inv = eqToHom (tensor_unit b).symm := by
    rw [← cancel_epi (ρ_ b).hom, Iso.hom_inv_id, rightUnitor_hom, eqToHom_trans, eqToHom_refl]
  rw [MonoidalCategory.whiskerRight_id, rightUnitor_hom, hinv]

open Classical in
/-- The components of the morphism `pointDiagram c ⟶ pointDiagram c'` induced by
`f : c ⟶ c'`: the identity of `0` at `∅`, and `f` at the non-empty subsets. -/
noncomputable def pointDiagramHomF (A : FinBasedSet)
    (hA : ∀ S T : Index A, Disjoint S.1 T.1 → S.1 = ∅ ∨ T.1 = ∅) {c c' : C} (f : c ⟶ c')
    (S : Index A) : (pointDiagram A hA c).X S ⟶ (pointDiagram A hA c').X S :=
  if h : S.1 = ∅ then eqToHom (by simp only [pointDiagram, if_pos h])
  else eqToHom (show (pointDiagram A hA c).X S = c from if_neg h) ≫ f ≫
    eqToHom (show c' = (pointDiagram A hA c').X S from (if_neg h).symm)

section
variable (A : FinBasedSet) (hA : ∀ S T : Index A, Disjoint S.1 T.1 → S.1 = ∅ ∨ T.1 = ∅)
  {c c' : C} (f : c ⟶ c')

/-- A point diagram is `0` at the empty subset. -/
theorem pointDiagram_X_pos {S : Index A} (h : S.1 = ∅) (c : C) :
    (pointDiagram A hA c).X S = 𝟙_ C := by
  simp only [pointDiagram, if_pos h]

/-- `pointDiagramHomF f` at an empty subset. -/
theorem pointDiagramHomF_pos {S : Index A} (h : S.1 = ∅) :
    pointDiagramHomF A hA f S = eqToHom (by simp only [pointDiagram, if_pos h]) := dif_pos h

/-- `pointDiagramHomF f` at a non-empty subset. -/
theorem pointDiagramHomF_neg {S : Index A} (h : S.1 ≠ ∅) :
    pointDiagramHomF A hA f S = eqToHom (show (pointDiagram A hA c).X S = c from if_neg h) ≫ f ≫
      eqToHom (show c' = (pointDiagram A hA c').X S from (if_neg h).symm) := dif_neg h

/-- The objects that the structure maps of a point diagram identify. -/
theorem pointDiagram_ρ_eq (c : C) (S T : Index A) (h : Disjoint S.1 T.1) :
    (pointDiagram A hA c).X S ⊗ (pointDiagram A hA c).X T =
      (pointDiagram A hA c).X (S.union T) := by
  rcases hA S T h with hS | hT
  · have : S.union T = T := Subtype.ext (by simp [Index.union, hS])
    rw [pointDiagram_X_pos A hA hS, unit_tensor, this]
  · have : S.union T = S := Subtype.ext (by simp [Index.union, hT])
    rw [pointDiagram_X_pos A hA hT, tensor_unit, this]

/-- The structure maps of a point diagram are identities. -/
theorem pointDiagram_ρ_hom (c : C) (S T : Index A) (h : Disjoint S.1 T.1) :
    ((pointDiagram A hA c).ρ S T h).hom = eqToHom (pointDiagram_ρ_eq A hA c S T h) := rfl

end

/-- The morphism `pointDiagram c ⟶ pointDiagram c'` of sum diagrams induced by
`f : c ⟶ c'`. -/
noncomputable def pointDiagramHom (A : FinBasedSet)
    (hA : ∀ S T : Index A, Disjoint S.1 T.1 → S.1 = ∅ ∨ T.1 = ∅) {c c' : C} (f : c ⟶ c') :
    pointDiagram A hA c ⟶ pointDiagram A hA c' where
  f := pointDiagramHomF A hA f
  f_empty := pointDiagramHomF_pos A hA f rfl
  comm S T h := by
    rw [pointDiagram_ρ_hom, pointDiagram_ρ_hom]
    by_cases hS : S.1 = ∅ <;> by_cases hT : T.1 = ∅
    · have hST : (S.union T).1 = ∅ := by simp [Index.union, hS, hT]
      rw [pointDiagramHomF_pos A hA f hS, pointDiagramHomF_pos A hA f hT,
        pointDiagramHomF_pos A hA f hST, tensorHom_def, eqToHom_whiskerRight, whiskerLeft_eqToHom,
        eqToHom_trans, eqToHom_trans, eqToHom_trans]
    · have hST : (S.union T).1 ≠ ∅ := by simpa [Index.union, hS] using hT
      rw [pointDiagramHomF_pos A hA f hS, pointDiagramHomF_neg A hA f hT,
        pointDiagramHomF_neg A hA f hST, tensorHom_def, eqToHom_whiskerRight,
        whiskerLeft_of_eq_unit (pointDiagram_X_pos A hA hS c')]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · have hST : (S.union T).1 ≠ ∅ := by simpa [Index.union, hT] using hS
      rw [pointDiagramHomF_neg A hA f hS, pointDiagramHomF_pos A hA f hT,
        pointDiagramHomF_neg A hA f hST, tensorHom_def', whiskerLeft_eqToHom,
        whiskerRight_of_eq_unit (pointDiagram_X_pos A hA hT c')]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · exact absurd (hA S T h) (by tauto)

omit [PermutativeCategory C] in
/-- Sum diagrams with the same objects and the same `ρ` (up to the identification of
objects) are equal. -/
theorem sumDiagram_ext {A : FinBasedSet} {D E : SumDiagram C A} (hX : D.X = E.X)
    (hρ : ∀ S T h, (D.ρ S T h).hom =
      eqToHom (by rw [hX]) ≫ (E.ρ S T h).hom ≫ eqToHom (by rw [hX])) : D = E := by
  cases D; cases E
  cases hX
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hρ
  congr
  funext S T h
  exact Iso.ext (hρ S T h)

/-- Pushing a point diagram forward along a based map that reflects empty preimages
gives the point diagram. -/
theorem map_pointDiagram {A B : FinBasedSet} (α : A ⟶ B)
    (hA : ∀ S T : Index A, Disjoint S.1 T.1 → S.1 = ∅ ∨ T.1 = ∅)
    (hB : ∀ S T : Index B, Disjoint S.1 T.1 → S.1 = ∅ ∨ T.1 = ∅)
    (hα : ∀ S : Index B, (S.pre α).1 = ∅ ↔ S.1 = ∅) (c : C) :
    (SumDiagram.map C α).obj (pointDiagram A hA c) = pointDiagram B hB c := by
  have hX : ((SumDiagram.map C α).obj (pointDiagram A hA c)).X = (pointDiagram B hB c).X :=
    funext fun S => by
      change (pointDiagram A hA c).X (S.pre α) = _
      by_cases h : S.1 = ∅
      · rw [pointDiagram_X_pos A hA ((hα S).2 h), pointDiagram_X_pos B hB h]
      · change (if (S.pre α).1 = ∅ then 𝟙_ C else c) = (if S.1 = ∅ then 𝟙_ C else c)
        rw [if_neg (fun h' => h ((hα S).1 h')), if_neg h]
  refine sumDiagram_ext hX fun S T h => ?_
  exact (pointDiagram_ρ_hom A hA c _ _ (h.preimage _)).trans
    (by rw [pointDiagram_ρ_hom, eqToHom_trans, eqToHom_trans]; rfl)

/-- The structure maps of `S⁰ = 1₊` send the non-base point to the non-base point, so
a subset and its preimage are empty together. -/
theorem sphereZero_pre_eq_empty_iff {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (S : Index ((sphereFinBased 0).obj k')) :
    (S.pre ((sphereFinBased 0).map θ)).1 = ∅ ↔ S.1 = ∅ := by
  refine ⟨fun h => ?_, fun h => by simp [Index.pre, h]⟩
  by_contra hS
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 hS
  obtain _ | w := w
  · exact S.2 hw
  let v : SSet.OpenCube.{0} 0 k := ⟨Fin.elim0, fun i => i.elim0⟩
  have hv : ((sphereFinBased 0).map θ).hom.toFun (some v) = some w :=
    (congrArg Option.some (Subtype.ext (funext fun i => i.elim0)) :
      (some ⟨_, fun i => i.elim0⟩ : Option (SSet.OpenCube.{0} 0 k')) = some w)
  have hmem : some v ∈ (S.pre ((sphereFinBased 0).map θ)).1 := by
    change ((sphereFinBased 0).map θ).hom.toFun (some v) ∈ S.1
    rw [hv]
    exact hw
  rw [h] at hmem
  exact hmem

/-- The level-`0` vertex map of `K(C)`: `c ↦` the vertex `mk₀ (pointDiagram _ _ c)` of
`K(C)₀ = N C(S⁰)` in simplicial degree `0`. -/
noncomputable def kTheoryVertex (c : C) : ((kTheory C).X 0).obj (op (SimplexCategory.mk 0)) :=
  ComposableArrows.mk₀ (pointDiagram _ (sphereZero_index _) c)

/-- The level-`0` edge map of `K(C)`: a morphism `f : c ⟶ c'` of `C` gives the `1`-simplex
`mk₁ (pointDiagramHom f)` of `K(C)₀`. -/
noncomputable def kTheoryEdge {c c' : C} (f : c ⟶ c') :
    ((kTheory C).X 0).obj (op (SimplexCategory.mk 1)) :=
  ComposableArrows.mk₁ (pointDiagramHom _ (sphereZero_index _) f)

/-- The `1`-simplex `kTheoryEdge f` starts at the vertex of `c`. -/
theorem kTheoryEdge_δ₁ {c c' : C} (f : c ⟶ c') :
    ((kTheory C).X 0).δ 1 (kTheoryEdge f) = kTheoryVertex c :=
  ComposableArrows.ext₀ (map_pointDiagram _ (sphereZero_index _) (sphereZero_index _)
    (sphereZero_pre_eq_empty_iff _) c)

/-- The `1`-simplex `kTheoryEdge f` ends at the vertex of `c'`. -/
theorem kTheoryEdge_δ₀ {c c' : C} (f : c ⟶ c') :
    ((kTheory C).X 0).δ 0 (kTheoryEdge f) = kTheoryVertex c' :=
  ComposableArrows.ext₀ (map_pointDiagram _ (sphereZero_index _) (sphereZero_index _)
    (sphereZero_pre_eq_empty_iff _) c')

/-- The non-base point `{1}` of `S⁰ₖ = 1₊`, as a subset. -/
def sphereZeroOne (k : SimplexCategoryᵒᵖ) : Index ((sphereFinBased 0).obj k) :=
  ⟨{some ⟨Fin.elim0, fun i => i.elim0⟩}, fun h => Option.some_ne_none _
    (Set.mem_singleton_iff.mp h).symm⟩

/-- `S⁰ₖ = 1₊` has a single non-empty subset missing the basepoint. -/
theorem sphereZero_index_eq {k : SimplexCategoryᵒᵖ} (S : Index ((sphereFinBased 0).obj k))
    (h : S.1 ≠ ∅) : S = sphereZeroOne k := by
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 h
  obtain _ | w := w
  · exact absurd hw S.2
  refine Subtype.ext (Set.ext fun x => ?_)
  obtain _ | x := x
  · exact ⟨fun hx => absurd hx S.2, fun hx => absurd hx (sphereZeroOne k).2⟩
  have hxw : x = w := Subtype.ext (funext fun i => i.elim0)
  subst hxw
  exact ⟨fun _ => congrArg some (Subtype.ext (funext fun i => i.elim0)), fun _ => hw⟩

/-- The level-`0` vertex map of `K(C)` is injective. -/
theorem kTheoryVertex_injective : Function.Injective (kTheoryVertex (C := C)) := fun c c' h => by
  have h1 := congrArg (fun F : ComposableArrows _ 0 => (F.obj 0).X (sphereZeroOne _)) h
  change (if _ then _ else c) = (if _ then _ else c') at h1
  rwa [if_neg (show (sphereZeroOne _).1 ≠ ∅ from Set.singleton_ne_empty _),
    if_neg (show (sphereZeroOne _).1 ≠ ∅ from Set.singleton_ne_empty _)] at h1

/-- Level `0` of `K(C)` in simplicial degree `0` contains the objects of `C`: `c ↦` the vertex of
`N C(S⁰₀) = N C(1₊)` with `X_{1} = c`, injectively (the degree-`0` part of `K(C)₀ ≅ N C`). -/
theorem kTheory_level_zero_vertices :
    ∃ v : C → ((kTheory C).X 0).obj (op (SimplexCategory.mk 0)), Function.Injective v :=
  ⟨kTheoryVertex, kTheoryVertex_injective⟩

end PointDiagram

/-- Test of `K^{free}(R)`, degree `0`: the vertices of level `0` contain the objects `n ≥ 0`
of `Gl(R)` (one per `B GLₙ(R)` in `K^{free}(R)₀ ≃ ∐ₙ B GLₙ(R)`), distinct objects giving distinct
vertices.
Catalogue: ht-def-quillen-s-algebraic-k-theory-of-a-ring-free-module-version. -/
theorem freeKTheory_level_zero_vertices (R : Type) [Ring R] :
    ∃ v : GLCategory R → ((Ring.freeKTheory R).X 0).obj (op (SimplexCategory.mk 0)),
      Function.Injective v :=
  kTheory_level_zero_vertices

/-- In `K^{free}(ℤ)₀` the vertices of the ranks `1` and `2` are distinct.
Catalogue: ht-def-quillen-s-algebraic-k-theory-of-a-ring-free-module-version. -/
theorem freeKTheory_int_vertices_ne :
    ∃ x y : ((Ring.freeKTheory ℤ).X 0).obj (op (SimplexCategory.mk 0)), x ≠ y := by
  obtain ⟨v, hv⟩ := freeKTheory_level_zero_vertices ℤ
  exact ⟨v ⟨⟨1⟩⟩, v ⟨⟨2⟩⟩, fun h => absurd (congrArg (·.obj.len) (hv h)) (by decide)⟩

/-- Level `0` of `K(R)` in simplicial degree `0` contains the objects `(n, P)` of `P(R)`,
injectively (the degree-`0` part of `K(R)₀ ≅ N P(R)`).
Catalogue: ht-def-algebraic-k-theory-spectrum-of-a-ring. -/
theorem kTheory_ring_level_zero_vertices (R : Type) [Ring R] :
    ∃ v : IdempotentCategory R → ((Ring.kTheory R).X 0).obj (op (SimplexCategory.mk 0)),
      Function.Injective v :=
  kTheory_level_zero_vertices

/-- In `K(ℤ)₀` the vertices of `(1, 0)` and `(0, 1)` are distinct, although the two objects are
isomorphic in `P(ℤ)` (`idempotent_zero_hom`): degree `0` of the nerve sees objects, not classes.
Catalogue: ht-def-algebraic-k-theory-spectrum-of-a-ring. -/
theorem kTheory_int_vertices_ne :
    ∃ x y : ((Ring.kTheory ℤ).X 0).obj (op (SimplexCategory.mk 0)), x ≠ y := by
  obtain ⟨v, hv⟩ := kTheory_ring_level_zero_vertices ℤ
  exact ⟨v ⟨p10⟩, v ⟨p01⟩, fun h => absurd (congrArg (·.obj.X.len) (hv h)) (by decide)⟩

/-- In `K(ℤ)₀` the vertices of `(1, 0)` and `(0, 1)` are joined by a `1`-simplex: the two objects
are isomorphic in `P(ℤ)` (both have image the zero module).
Catalogue: ht-def-algebraic-k-theory-spectrum-of-a-ring. -/
theorem kTheory_int_vertices_joined :
    ∃ s : ((Ring.kTheory ℤ).X 0).obj (op (SimplexCategory.mk 1)),
      ((Ring.kTheory ℤ).X 0).δ 1 s = kTheoryVertex (⟨p10⟩ : IdempotentCategory ℤ) ∧
        ((Ring.kTheory ℤ).X 0).δ 0 s = kTheoryVertex (⟨p01⟩ : IdempotentCategory ℤ) := by
  obtain ⟨f⟩ := idempotent_zero_hom
  exact ⟨kTheoryEdge f, kTheoryEdge_δ₁ f, kTheoryEdge_δ₀ f⟩

/-- The object `(0, 1)` of `P(0)`. -/
abbrev punit01 : Idempotents.Karoubi (BlockCategory PUnit) :=
  ⟨⟨0⟩, (1 : Matrix (Fin 0) (Fin 0) PUnit), Matrix.ext fun i _ => i.elim0⟩

/-- The object `(1, 1)` of `P(0)`. -/
abbrev punit11 : Idempotents.Karoubi (BlockCategory PUnit) :=
  ⟨⟨1⟩, (1 : Matrix (Fin 1) (Fin 1) PUnit), Matrix.mul_one _⟩

/-- Over the zero ring the vertices of `(0, 1)` and `(1, 1)` in `K(0)₀` are joined by a
`1`-simplex: `0 = 0¹` as modules, so `(0, 1) ≅ (1, 1)` in `P(0)` (`K₀(0) = 0`).
Catalogue: ht-def-algebraic-k-theory-spectrum-of-a-ring. -/
theorem kTheory_zero_ring_vertices_joined :
    ∃ s : ((Ring.kTheory PUnit).X 0).obj (op (SimplexCategory.mk 1)),
      ((Ring.kTheory PUnit).X 0).δ 1 s = kTheoryVertex (⟨punit01⟩ : IdempotentCategory PUnit) ∧
        ((Ring.kTheory PUnit).X 0).δ 0 s =
          kTheoryVertex (⟨punit11⟩ : IdempotentCategory PUnit) := by
  let f : punit01 ⟶ punit11 := ⟨(0 : Matrix (Fin 0) (Fin 1) PUnit), Matrix.ext fun i _ => i.elim0⟩
  let g : punit11 ⟶ punit01 := ⟨(0 : Matrix (Fin 1) (Fin 0) PUnit), Matrix.ext fun _ j => j.elim0⟩
  let e : (⟨punit01⟩ : IdempotentCategory PUnit) ⟶ ⟨punit11⟩ :=
    ⟨f, ⟨g, Idempotents.Karoubi.hom_ext _ _ (Matrix.ext fun (i : Fin 0) _ => i.elim0),
      Idempotents.Karoubi.hom_ext _ _ (Matrix.ext fun _ _ => rfl)⟩⟩
  exact ⟨kTheoryEdge e, kTheoryEdge_δ₁ e, kTheoryEdge_δ₀ e⟩

/-- Over the zero ring no `1`-simplex of `K^{free}(0)₀` joins the vertices of `0` and `1`: `Gl(R)`
has no morphism between different ranks (Schwede's `n = m`), although `0 ≅ 0¹` as modules.
Catalogue: ht-def-quillen-s-algebraic-k-theory-of-a-ring-free-module-version. -/
theorem freeKTheory_zero_ring_vertices_not_joined :
    ¬ ∃ s : ((Ring.freeKTheory PUnit).X 0).obj (op (SimplexCategory.mk 1)),
      ((Ring.freeKTheory PUnit).X 0).δ 1 s = kTheoryVertex (⟨⟨0⟩⟩ : GLCategory PUnit) ∧
        ((Ring.freeKTheory PUnit).X 0).δ 0 s = kTheoryVertex (⟨⟨1⟩⟩ : GLCategory PUnit) := by
  rintro ⟨s, h1, h0⟩
  have e1 := congrArg (fun F : ComposableArrows _ 0 => (F.obj 0).X (sphereZeroOne _)) h1
  have e0 := congrArg (fun F : ComposableArrows _ 0 => (F.obj 0).X (sphereZeroOne _)) h0
  change (s.obj 0).X (Index.pre _ (sphereZeroOne _)) = (if _ then _ else _) at e1
  change (s.obj 1).X (Index.pre _ (sphereZeroOne _)) = (if _ then _ else _) at e0
  rw [if_neg (show (sphereZeroOne _).1 ≠ ∅ from Set.singleton_ne_empty _)] at e1 e0
  obtain ⟨U1, hU1, e1⟩ : ∃ U, U.1 ≠ ∅ ∧ (s.obj 0).X U = ⟨⟨0⟩⟩ :=
    ⟨_, fun h => Set.singleton_ne_empty _ ((sphereZero_pre_eq_empty_iff _ _).1 h), e1⟩
  obtain ⟨U0, hU0, e0⟩ : ∃ U, U.1 ≠ ∅ ∧ (s.obj 1).X U = ⟨⟨1⟩⟩ :=
    ⟨_, fun h => Set.singleton_ne_empty _ ((sphereZero_pre_eq_empty_iff _ _).1 h), e0⟩
  obtain rfl : U0 = U1 := (sphereZero_index_eq U0 hU0).trans (sphereZero_index_eq U1 hU1).symm
  have hlen : ((s.obj 0).X U0).obj.len = ((s.obj 1).X U0).obj.len := ((s.map' 0 1).f U0).property.2
  rw [e1, e0] at hlen
  exact absurd hlen (by decide)

open CoordinateFree in
/-- The Eilenberg–Mac Lane predicate gives two clauses: `πₙ H` has at most one element for `n ≠ 0`, and
`π₀ H ≅ A` as groups at every level of dimension `≥ 2`.
Catalogue: ht-not-mod-a-overloaded-for-a-discrete-commutative-ring-identified. -/
theorem isEilenbergMacLane_clauses {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] {𝕃 : Monad (Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))}
    {L : LSmashStructure 𝕃} (H : L.CommSAlgebra) (A : Type) [CommRing A]
    (hH : H.IsEilenbergMacLane A) :
    (∀ (n : ℤ) (V : (IndexingSet.univ : IndexingSet U)) (h : 0 ≤ n + finrank ℝ V.1), n ≠ 0 →
      Subsingleton (H.carrier.obj.A.homotopyGroup n V h)) ∧
    ∀ (V : (IndexingSet.univ : IndexingSet U)) (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1)
      [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)],
      Nonempty (H.carrier.obj.A.homotopyGroup 0 V h ≃* Multiplicative A) := by
  obtain ⟨E, hE⟩ := hH
  refine ⟨fun n V h hn => ?_, fun V h _ => ?_⟩
  · have := E.isEM n V h hn
    rwa [hE] at this
  · have e := E.π₀Equiv V h
    rw [hE] at e
    exact ⟨(AddEquiv.toMultiplicativeLeft e).symm⟩

open CoordinateFree in
/-- A commutative S-algebra whose `π₀` (at some level of dimension `≥ 2`) is a point is not `Hℤ`.
Catalogue: ht-not-mod-a-overloaded-for-a-discrete-commutative-ring-identified. -/
theorem not_isEilenbergMacLane_int {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] {𝕃 : Monad (Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))}
    {L : LSmashStructure 𝕃} (H : L.CommSAlgebra) (V : (IndexingSet.univ : IndexingSet U))
    (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)]
    (hs : Subsingleton (H.carrier.obj.A.homotopyGroup 0 V h)) :
    ¬ H.IsEilenbergMacLane ℤ := fun hH => by
  obtain ⟨e⟩ := (isEilenbergMacLane_clauses H ℤ hH).2 V h
  exact absurd (e.symm.injective (hs.elim (e.symm (Multiplicative.ofAdd 0))
    (e.symm (Multiplicative.ofAdd 1)))) (by decide)

open CoordinateFree in
/-- `π₀` is pinned at least as a group: `H = H(ℤ/4)` and `H = H(ℤ/2 × ℤ/2)` exclude each other (at
a level of dimension `≥ 2`), though the two rings have the same cardinality.
Catalogue: ht-not-mod-a-overloaded-for-a-discrete-commutative-ring-identified. -/
theorem isEilenbergMacLane_zmod_four_not_klein {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [IsUniverse U]
    {𝕃 : Monad (Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))}
    {L : LSmashStructure 𝕃} (H : L.CommSAlgebra) (V : (IndexingSet.univ : IndexingSet U))
    (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) [Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1)] :
    H.IsEilenbergMacLane (ZMod 4) → ¬ H.IsEilenbergMacLane (ZMod 2 × ZMod 2) := fun h4 h22 => by
  obtain ⟨e4⟩ := (isEilenbergMacLane_clauses H (ZMod 4) h4).2 V h
  obtain ⟨e22⟩ := (isEilenbergMacLane_clauses H (ZMod 2 × ZMod 2) h22).2 V h
  let f : ZMod 4 ≃+ ZMod 2 × ZMod 2 := MulEquiv.toAdditive (e4.symm.trans e22)
  have h2 : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
  have : (1 + 1 : ZMod 4) = 0 := f.injective (by rw [map_add, h2, map_zero])
  exact absurd this (by decide)

open CoordinateFree in
/-- The zero ring: if `H = H0` then every homotopy group of `H` at every level of dimension `≥ 2`
has at most one element (`πₙ = 0` for `n ≠ 0`, and `π₀ ≅ 0`).
Catalogue: ht-not-mod-a-overloaded-for-a-discrete-commutative-ring-identified. -/
theorem isEilenbergMacLane_punit_subsingleton {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [IsUniverse U]
    {𝕃 : Monad (Spectrum.{0, 0} (IndexingSet.univ : IndexingSet U))}
    {L : LSmashStructure 𝕃} (H : L.CommSAlgebra) (hH : H.IsEilenbergMacLane PUnit.{1}) :
    ∀ (n : ℤ) (V : (IndexingSet.univ : IndexingSet U)) (h : 0 ≤ n + finrank ℝ V.1),
      2 ≤ finrank ℝ V.1 → Subsingleton (H.carrier.obj.A.homotopyGroup n V h) := by
  intro n V h h2
  by_cases hn : n = 0
  · subst hn
    have : Fact (2 ≤ (0 : ℤ) + finrank ℝ V.1) := ⟨by omega⟩
    obtain ⟨e⟩ := (isEilenbergMacLane_clauses H PUnit hH).2 V h
    exact ⟨fun a b => e.injective (Subsingleton.elim (α := PUnit.{1}) _ _)⟩
  · exact (isEilenbergMacLane_clauses H PUnit hH).1 n V h hn

/-- The object `2` of `Gl(ℤ)`: the free left `ℤ`-module `ℤ²` of row vectors, whose
endomorphisms in `Gl(ℤ)` are `GL₂(ℤ)` (Schwede, Symmetric spectra, Example 7.35, objects `n ≥ 0`).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
def blockCategoryIntTwo : BlockCategory ℤ := ⟨2⟩

end DiscreteRingSanity
