import Canon.CobordismGeneral.Algebras.Proofs.BarCells
import Canon.CobordismGeneral.Algebras.Proofs.FamilyVectors
import Canon.CobordismGeneral.Algebras.Proofs.SeparableBimodule
import Canon.CobordismGeneral.Algebras.Proofs.SeparableEdges
import Canon.CobordismGeneral.Algebras.Proofs.SufficiencyFamily

/-!
# An algebra and its opposite as a word of four letters

For a finite separable algebra `A` the family over `⟨4⟩` whose algebras at the four labels are
`Aᵐᵒᵖ, A, Aᵐᵒᵖ, A` is an object of the bar construction of the finite separable families, and
the objects read from it along maps of labels have these algebras and their products.

## Main definitions and results

* `CobordismGeneral.Algebras.dualWord`: the family; `oddEquiv`, `evenEquiv`: its algebras.
* `CobordismGeneral.Algebras.exists_dualWord_shift`: the first two letters are the last two.
-/

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita

noncomputable section

namespace CobordismGeneral.Algebras

variable {k : Type} [Field k]

/-- Two maps of labels equal to the Segal morphisms of `⟨2⟩` see every pair of isomorphisms as
one isomorphism. -/
theorem IsSegalCategories.exists_iso_pair {G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}}
    (hG : IsSegalCategories G) (g₀ g₁ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
    (h₀ : g₀ = SegalGamma.segalMorphism 2 0) (h₁ : g₁ = SegalGamma.segalMorphism 2 1)
    {x y : (G.obj (2 : ℕ)).obj (op ⦋0⦌)}
    (φ₀ : ((G.map g₀).app (op ⦋0⦌)).toFunctor.obj x ≅ ((G.map g₀).app (op ⦋0⦌)).toFunctor.obj y)
    (φ₁ : ((G.map g₁).app (op ⦋0⦌)).toFunctor.obj x ≅ ((G.map g₁).app (op ⦋0⦌)).toFunctor.obj y) :
    ∃ φ : x ≅ y, ((G.map g₀).app (op ⦋0⦌)).toFunctor.mapIso φ = φ₀ ∧
      ((G.map g₁).app (op ⦋0⦌)).toFunctor.mapIso φ = φ₁ := by
  subst h₀ h₁
  have := hG.singletons 2 (op ⦋0⦌)
  let π := Functor.pi' fun β : Fin 2 =>
    ((G.map (SegalGamma.segalMorphism 2 β)).app (op ⦋0⦌)).toFunctor
  let φ := π.preimageIso (X := x) (Y := y) (Pi.isoMk (Fin.cases φ₀ (Fin.cases φ₁ fun i => i.elim0)))
  have h := π.map_preimage (X := x) (Y := y)
    (Pi.isoMk (Fin.cases φ₀ (Fin.cases φ₁ fun i => i.elim0)) : π.obj x ≅ π.obj y).hom
  exact ⟨φ, Iso.ext (congrFun h 0), Iso.ext (congrFun h 1)⟩

/-- A pair of isomorphisms of the two short sides of triangles comes from one isomorphism. -/
theorem IsSegalCategories.exists_iso_sides {G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}}
    (hG : IsSegalCategories G) {x y : (barObjects G).obj (op ⦋2⦌)}
    (φ₀ : (chainPull (barObjects G) (SimplexCategory.δ (n := 1) (2 : Fin 3))).obj x ≅
      (chainPull (barObjects G) (SimplexCategory.δ (n := 1) (2 : Fin 3))).obj y)
    (φ₁ : (chainPull (barObjects G) (SimplexCategory.δ (n := 1) (0 : Fin 3))).obj x ≅
      (chainPull (barObjects G) (SimplexCategory.δ (n := 1) (0 : Fin 3))).obj y) :
    ∃ φ : x ≅ y, (chainPull (barObjects G) (SimplexCategory.δ (n := 1) (2 : Fin 3))).mapIso φ = φ₀ ∧
      (chainPull (barObjects G) (SimplexCategory.δ (n := 1) (0 : Fin 3))).mapIso φ = φ₁ :=
  hG.exists_iso_pair (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) (2 : Fin 3)).op)
    (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) (0 : Fin 3)).op)
    (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) φ₀ φ₁

/-- A side of a triangle of the bar construction. -/
abbrev sidePoint (x : (barObjects (separableFunctor k)).obj (op ⦋2⦌)) (i : Fin 3) : SepPoint k :=
  (chainPull (barObjects (separableFunctor k)) (SimplexCategory.δ (n := 1) i)).obj x

/-- The isomorphism of sides of an isomorphism of triangles. -/
def sideIso {x y : (barObjects (separableFunctor k)).obj (op ⦋2⦌)} (φ : x ≅ y) (i : Fin 3) :
    sidePoint x i ≅ sidePoint y i :=
  (chainPull (barObjects (separableFunctor k)) (SimplexCategory.δ (n := 1) i)).mapIso φ

section Word

variable (A : Alg2.{0} k) [hfin : Module.Finite k A.carrier]

/-- The opposite algebra. -/
abbrev oppositeAlg : Alg2.{0} k := ⟨A.carrierᵐᵒᵖ⟩

/-- The chains without steps at the four labels. -/
def dualLetters : Fin 4 → Chain k 0 :=
  ![constChain (oppositeAlg A) rank_le_aleph0_of_finite 0, constChain A rank_le_aleph0_of_finite 0,
    constChain (oppositeAlg A) rank_le_aleph0_of_finite 0, constChain A rank_le_aleph0_of_finite 0]

/-- The algebra at an odd label is the opposite. -/
def oddEquiv (β : Fin 4) (hβ : β = 0 ∨ β = 2) :
    A.carrierᵐᵒᵖ ≃ₐ[k] ((familyOfChains (dualLetters A)).algAt (Labels.single β)).carrier :=
  (constChainEquiv (oppositeAlg A) rank_le_aleph0_of_finite 0).trans
    (Chain.Hom.vertexEquiv (eqToHom (by rcases hβ with rfl | rfl <;> rfl) ≫
      (familyOfChainsSingle (dualLetters A) β).inv) 0)

/-- The algebra at an even label is the algebra. -/
def evenEquiv (β : Fin 4) (hβ : β = 1 ∨ β = 3) :
    A.carrier ≃ₐ[k] ((familyOfChains (dualLetters A)).algAt (Labels.single β)).carrier :=
  (constChainEquiv A rank_le_aleph0_of_finite 0).trans
    (Chain.Hom.vertexEquiv (eqToHom (by rcases hβ with rfl | rfl <;> rfl) ≫
      (familyOfChainsSingle (dualLetters A) β).inv) 0)

variable {A} (hA : Frobenius.IsSeparableAlgebra k A.carrier)

include hA in
/-- The family of the four letters is finite separable. -/
theorem subProp_dualLetters :
    subProp (familyFunctor k) (finiteSeparableString k) (4 : ℕ) (op ⦋0⦌)
      (familyOfChains (dualLetters A)) :=
  (subProp_finiteSeparableString_iff (m := 4) (p := 0) (familyOfChains (dualLetters A))).2
    (Family.isFiniteSeparable_of_singles _ fun β => by
      by_cases h : β = 0 ∨ β = 2
      · exact Chain.isFiniteSeparable_point (B := oppositeAlg A) (oddEquiv A β h) inferInstance
          (isSeparableAlgebra_op hA)
      · exact Chain.isFiniteSeparable_point (evenEquiv A β (by fin_cases β <;> simp_all)) hfin hA)

/-- The word `Aᵐᵒᵖ, A, Aᵐᵒᵖ, A` as an object over `⟨4⟩`. -/
def dualWord : (barObjects (separableFunctor k)).obj (op ⦋4⦌) :=
  ⟨familyOfChains (dualLetters A), subProp_dualLetters hA⟩

/-- The family underlying the word. -/
abbrev dualFamily (A : Alg2.{0} k) [Module.Finite k A.carrier] : Family k 4 0 :=
  familyOfChains (dualLetters A)

end Word

/-- The labels that an edge of `⦋4⦌` reads. -/
abbrev edgeLabels (θ : ⦋1⦌ ⟶ ⦋4⦌) : Labels 4 :=
  Labels.preimage (SegalGamma.ofSimplex.map θ.op).hom.toFun
    (SegalGamma.ofSimplex.map θ.op).hom.map_point (Labels.single (0 : Fin 1))

/-- The labels that a side of a triangle of `⦋4⦌` reads. -/
abbrev sideLabels (a b c : Fin 5) (i : Fin 3) : Labels 4 :=
  Labels.preimage (SegalGamma.ofSimplex.map (SimplexCategory.mkOfLeComp (n := 4) a (a ⊔ b)
      (a ⊔ b ⊔ c) le_sup_left le_sup_left).op).hom.toFun
    (SegalGamma.ofSimplex.map (SimplexCategory.mkOfLeComp (n := 4) a (a ⊔ b)
      (a ⊔ b ⊔ c) le_sup_left le_sup_left).op).hom.map_point
    (Labels.preimage (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) i).op).hom.toFun
      (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) i).op).hom.map_point
      (Labels.single (0 : Fin 1)))

/-- The labels of a side of a triangle, as a decidable predicate. -/
theorem sideLabels_eq {a b c : Fin 5} {i : Fin 3} {S : Labels 4} (P : Fin 5 → Prop)
    (hS : ∀ x, S.1 x ↔ P x)
    (h : ∀ x, cutIndex (SimplexCategory.δ (n := 1) i).toOrderHom
      (cutIndex (SimplexCategory.mkOfLeComp (n := 4) a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
        le_sup_left).toOrderHom x) = (1 : Fin 2) ↔ P x) :
    sideLabels a b c i = S :=
  Labels.ext fun x => (h x).trans (hS x).symm

/-- A side of a triangle at a single label. -/
theorem sideLabels_eq_single {a b c : Fin 5} {i : Fin 3} (β : Fin 4)
    (h : ∀ x, cutIndex (SimplexCategory.δ (n := 1) i).toOrderHom
      (cutIndex (SimplexCategory.mkOfLeComp (n := 4) a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
        le_sup_left).toOrderHom x) = (1 : Fin 2) ↔ x = β.succ) :
    sideLabels a b c i = Labels.single β :=
  sideLabels_eq _ (fun _ => Iff.rfl) h

/-- A side of a triangle with no label. -/
theorem sideLabels_eq_empty {a b c : Fin 5} {i : Fin 3}
    (h : ∀ x, ¬ cutIndex (SimplexCategory.δ (n := 1) i).toOrderHom
      (cutIndex (SimplexCategory.mkOfLeComp (n := 4) a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
        le_sup_left).toOrderHom x) = (1 : Fin 2)) :
    sideLabels a b c i = Labels.empty 4 :=
  sideLabels_eq (fun _ => False) (fun _ => Iff.rfl) fun x => iff_false_intro (h x)

/-- Two sides with the same labels. -/
theorem sideLabels_congr {a b c a' b' c' : Fin 5} {i i' : Fin 3}
    (h : ∀ x, cutIndex (SimplexCategory.δ (n := 1) i).toOrderHom
      (cutIndex (SimplexCategory.mkOfLeComp (n := 4) a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
        le_sup_left).toOrderHom x) = (1 : Fin 2) ↔
      cutIndex (SimplexCategory.δ (n := 1) i').toOrderHom
      (cutIndex (SimplexCategory.mkOfLeComp (n := 4) a' (a' ⊔ b') (a' ⊔ b' ⊔ c') le_sup_left
        le_sup_left).toOrderHom x) = (1 : Fin 2)) :
    sideLabels a b c i = sideLabels a' b' c' i' :=
  Labels.ext h

/-- The two short sides of the triangle partition the labels of the long one. -/
theorem isPartition_sides : Labels.IsPartition
    (Labels.preimage
      (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) (2 : Fin 3)).op).hom.toFun
      (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) (2 : Fin 3)).op).hom.map_point
      (Labels.single (0 : Fin 1)))
    (Labels.preimage
      (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) (0 : Fin 3)).op).hom.toFun
      (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) (0 : Fin 3)).op).hom.map_point
      (Labels.single (0 : Fin 1)))
    (Labels.preimage
      (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) (1 : Fin 3)).op).hom.toFun
      (SegalGamma.ofSimplex.map (SimplexCategory.δ (n := 1) (1 : Fin 3)).op).hom.map_point
      (Labels.single (0 : Fin 1))) :=
  ⟨show ∀ x : Fin 3, ¬ (cutIndex (SimplexCategory.δ (n := 1) 2).toOrderHom x = (0 : Fin 1).succ ∧
      cutIndex (SimplexCategory.δ (n := 1) 0).toOrderHom x = (0 : Fin 1).succ) by decide,
    show ∀ x : Fin 3, cutIndex (SimplexCategory.δ (n := 1) 1).toOrderHom x = (0 : Fin 1).succ ↔
      cutIndex (SimplexCategory.δ (n := 1) 2).toOrderHom x = (0 : Fin 1).succ ∨
        cutIndex (SimplexCategory.δ (n := 1) 0).toOrderHom x = (0 : Fin 1).succ by decide⟩

/-- The two short sides of a triangle make up the long one. -/
theorem isPartition_sideLabels (a b c : Fin 5) :
    Labels.IsPartition (sideLabels a b c 2) (sideLabels a b c 0) (sideLabels a b c 1) :=
  isPartition_sides.preimage (f := (SegalGamma.ofSimplex.map (SimplexCategory.mkOfLeComp (n := 4)
    a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left).op).hom.toFun) _

section Shift

variable {A : Alg2.{0} k} [Module.Finite k A.carrier]
  (hA : Frobenius.IsSeparableAlgebra k A.carrier)

/-- A triangle of the word. -/
abbrev wordTriangle (a b c : Fin 5) : (barObjects (separableFunctor k)).obj (op ⦋2⦌) :=
  chainTriangle (barObjects (separableFunctor k)) (dualWord hA) a b c

/-- A side of a triangle of the word. -/
abbrev wordSide (a b c : Fin 5) (i : Fin 3) : SepPoint k :=
  sidePoint (wordTriangle hA a b c) i

/-- The algebra of a side of a triangle of the word is that of its labels. -/
theorem sepAlg_side (a b c : Fin 5) (i : Fin 3) :
    sepAlg (wordSide hA a b c i) =
      (dualFamily A).algAt (sideLabels a b c i) :=
  rfl

/-- Equal algebras are isomorphic. -/
def algEquivOfEq {B C : Alg2.{0} k} (h : B = C) : B.carrier ≃ₐ[k] C.carrier :=
  h ▸ AlgEquiv.refl

/-- The algebra of the labels of a side, as the algebra of the side. -/
def sideEquiv (a b c : Fin 5) (i : Fin 3) :
    ((dualFamily A).algAt (sideLabels a b c i)).carrier ≃ₐ[k]
      (sepAlg (wordSide hA a b c i)).carrier :=
  algEquivOfEq (sepAlg_side hA a b c i).symm

/-- The identification of a side keeps the vectors. -/
theorem sepVec_sideEquiv (a b c : Fin 5) (i : Fin 3)
    (x : ((dualFamily A).algAt (sideLabels a b c i)).carrier) :
    sepVec (sideEquiv hA a b c i x) = (dualFamily A).vec x :=
  rfl

/-- An isomorphism of objects made from two identifications with one algebra carries one to the
other. -/
theorem sepVec_sepAlgEquiv_of_eq {x y : SepPoint k} {P : Type} [Ring P] [Algebra k P]
    (e : P ≃ₐ[k] (sepAlg x).carrier) (e' : P ≃ₐ[k] (sepAlg y).carrier) (t : x ≅ y)
    (ht : t = sepIso (e.symm.trans e')) (r : P) (z : (sepAlg x).carrier)
    (hz : sepVec z = sepVec (e r)) : sepVec (sepAlgEquiv t z) = sepVec (e' r) := by
  obtain rfl := sepVec_injective hz
  rw [ht, sepAlgEquiv_sepIso]
  simp

/-- The algebra of a side, identified with an algebra known at its labels. -/
def sideLetter {a b c : Fin 5} {i : Fin 3} {S : Labels 4} (h : sideLabels a b c i = S) {P : Type}
    [Ring P] [Algebra k P] (f : P ≃ₐ[k] ((dualFamily A).algAt S).carrier) :
    P ≃ₐ[k] (sepAlg (wordSide hA a b c i)).carrier :=
  (f.trans ((dualFamily A).labEquiv h.symm)).trans (sideEquiv hA a b c i)

/-- The identification of a side with a known algebra keeps the vectors. -/
theorem sepVec_sideLetter {a b c : Fin 5} {i : Fin 3} {S : Labels 4}
    (h : sideLabels a b c i = S) {P : Type} [Ring P] [Algebra k P]
    (f : P ≃ₐ[k] ((dualFamily A).algAt S).carrier) (r : P) :
    sepVec (sideLetter hA h f r) = (dualFamily A).vec (f r) :=
  (sepVec_sideEquiv hA a b c i _).trans (Family.vec_labEquiv h.symm (f r))

/-- An isomorphism of two sides made from identifications with one algebra, on vectors. -/
theorem sepVec_sepAlgEquiv_sideLetter {a b c a' b' c' : Fin 5} {i i' : Fin 3} {S S' : Labels 4}
    (h : sideLabels a b c i = S) (h' : sideLabels a' b' c' i' = S') {P : Type} [Ring P]
    [Algebra k P] (f : P ≃ₐ[k] ((dualFamily A).algAt S).carrier)
    (f' : P ≃ₐ[k] ((dualFamily A).algAt S').carrier)
    (t : wordSide hA a b c i ≅ wordSide hA a' b' c' i')
    (ht : t = sepIso ((sideLetter hA h f).symm.trans (sideLetter hA h' f'))) (r : P)
    (z : (sepAlg (wordSide hA a b c i)).carrier)
    (hz : sepVec z = (dualFamily A).vec (f r)) :
    sepVec (sepAlgEquiv t z) = (dualFamily A).vec (f' r) :=
  (sepVec_sepAlgEquiv_of_eq _ _ t ht r z (hz.trans (sepVec_sideLetter hA h f r).symm)).trans
    (sepVec_sideLetter hA h' f' r)

include hA in
/-- The first two letters are carried onto the last two. -/
theorem exists_dualWord_shift (hG : IsSegalCategories (separableFunctor k)) :
    ∃ φ : wordTriangle hA 0 1 2 ≅ wordTriangle hA 2 3 4,
      (∀ r (x : (sepAlg (wordSide hA 0 1 2 2)).carrier),
        sepVec x = (dualFamily A).vec (oddEquiv A 0 (by decide) r) →
          sepVec (sepAlgEquiv (sideIso φ 2) x) =
                (dualFamily A).vec (oddEquiv A 2 (by decide) r)) ∧
        ∀ r (x : (sepAlg (wordSide hA 0 1 2 0)).carrier),
          sepVec x = (dualFamily A).vec (evenEquiv A 1 (by decide) r) →
            sepVec (sepAlgEquiv (sideIso φ 0) x) =
                  (dualFamily A).vec (evenEquiv A 3 (by decide) r) := by
  have e₀ := sideLabels_eq_single (a := 0) (b := 1) (c := 2) (i := 2) 0 (by decide)
  have e₀' := sideLabels_eq_single (a := 2) (b := 3) (c := 4) (i := 2) 2 (by decide)
  have e₁ := sideLabels_eq_single (a := 0) (b := 1) (c := 2) (i := 0) 1 (by decide)
  have e₁' := sideLabels_eq_single (a := 2) (b := 3) (c := 4) (i := 0) 3 (by decide)
  obtain ⟨φ, h₀, h₁⟩ := hG.exists_iso_sides
    (sepIso ((sideLetter hA e₀ (oddEquiv A 0 (by decide))).symm.trans
      (sideLetter hA e₀' (oddEquiv A 2 (by decide)))))
    (sepIso ((sideLetter hA e₁ (evenEquiv A 1 (by decide))).symm.trans
      (sideLetter hA e₁' (evenEquiv A 3 (by decide)))))
  exact ⟨φ, fun r x hx => sepVec_sepAlgEquiv_sideLetter hA e₀ e₀' _ _ _ h₀ r x hx,
    fun r x hx => sepVec_sepAlgEquiv_sideLetter hA e₁ e₁' _ _ _ h₁ r x hx⟩

end Shift

end CobordismGeneral.Algebras
