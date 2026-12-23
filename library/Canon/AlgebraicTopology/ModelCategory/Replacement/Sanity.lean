import Canon.AlgebraicTopology.ModelCategory.Replacement
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Types.Coproducts

universe v u

open CategoryTheory
open Limits MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u}
  [Category.{v} C] [ModelCategory C]

section Factorization

variable {A B : C} {g : A ⟶ B}
  (d : MapFactorizationData (trivialCofibrations C) (fibrations C) g)
  (e : MapFactorizationData (cofibrations C) (trivialFibrations C) g)

/-- The comparison map `ξ(g)` respects the maps from `A`, that is, `ξ(g) ∘ i(g) = j(g)`.
Catalogue: ht-con-comparison-map-f-between-the-two-functorial-factorizations-o. -/
theorem factorizationComparison_fac_left :
    d.i ≫ factorizationComparison d e = e.i := by
  unfold factorizationComparison
  simp

/-- The comparison map `ξ(g)` respects the maps to `B`, that is, `q(g) ∘ ξ(g) = p(g)`.
Catalogue: ht-con-comparison-map-f-between-the-two-functorial-factorizations-o. -/
theorem factorizationComparison_fac_right :
    factorizationComparison d e ≫ e.p = d.p := by
  unfold factorizationComparison
  simp

/-- The comparison map `ξ(g)` of a weak equivalence `g` is itself a weak equivalence.
Catalogue: ht-con-comparison-map-f-between-the-two-functorial-factorizations-o. -/
theorem weakEquivalence_factorizationComparison
    [WeakEquivalence g] : WeakEquivalence (factorizationComparison d e) := by
  have hp : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  have hcomp : WeakEquivalence (factorizationComparison d e ≫ e.p) := by
    rwa [factorizationComparison_fac_right]
  exact weakEquivalence_of_postcomp _ e.p

end Factorization

section Replacement

variable {A B QA QB RA RB : C} (g : A ⟶ B)

/-- The square relating `Qg` to `g` commutes: `t ∘ Qg = g ∘ s`.
Catalogue: ht-con-induced-maps-qf-qx-qy-and-rf-rx-ry-on-cofibrant-fibrant-repl. -/
theorem cofibrantReplacementMap_fac (s : QA ⟶ A) (t : QB ⟶ B)
    [IsCofibrant QA] [Fibration t] [WeakEquivalence t] :
    cofibrantReplacementMap g s t ≫ t = s ≫ g := by
  unfold cofibrantReplacementMap
  simp

/-- Provided `s` and `t` are weak equivalences, `Qg` is one exactly when `g` is.
Catalogue: ht-con-induced-maps-qf-qx-qy-and-rf-rx-ry-on-cofibrant-fibrant-repl. -/
theorem weakEquivalence_cofibrantReplacementMap_iff (s : QA ⟶ A) (t : QB ⟶ B)
    [IsCofibrant QA] [Fibration t] [WeakEquivalence t] [WeakEquivalence s] :
    WeakEquivalence (cofibrantReplacementMap g s t) ↔ WeakEquivalence g := by
  have key := weakEquivalence_postcomp_iff (cofibrantReplacementMap g s t) t
  rw [cofibrantReplacementMap_fac, weakEquivalence_precomp_iff] at key
  exact key.symm

/-- The square relating `g` to `Rg` commutes: `Rg ∘ j = k ∘ g`.
Catalogue: ht-con-induced-maps-qf-qx-qy-and-rf-rx-ry-on-cofibrant-fibrant-repl. -/
theorem fibrantReplacementMap_fac (j : A ⟶ RA) (k : B ⟶ RB)
    [Cofibration j] [WeakEquivalence j] [IsFibrant RB] :
    j ≫ fibrantReplacementMap g j k = g ≫ k := by
  unfold fibrantReplacementMap
  simp

/-- Provided `j` and `k` are weak equivalences, `Rg` is one exactly when `g` is.
Catalogue: ht-con-induced-maps-qf-qx-qy-and-rf-rx-ry-on-cofibrant-fibrant-repl. -/
theorem weakEquivalence_fibrantReplacementMap_iff (j : A ⟶ RA) (k : B ⟶ RB)
    [Cofibration j] [WeakEquivalence j] [IsFibrant RB] [WeakEquivalence k] :
    WeakEquivalence (fibrantReplacementMap g j k) ↔ WeakEquivalence g := by
  rw [← weakEquivalence_precomp_iff j, fibrantReplacementMap_fac]
  exact weakEquivalence_postcomp_iff g k

end Replacement

section Bifibrant

variable {K QK RK RQK QRK : C}
  (s : QK ⟶ K) (j : K ⟶ RK) (j' : QK ⟶ RQK) (s' : QRK ⟶ RK)
  (Qj : QK ⟶ QRK) (Rs : RQK ⟶ RK)
  (sqQ : Qj ≫ s' = s ≫ j) (sqR : j' ≫ Rs = s ≫ j)
  [Cofibration j'] [Fibration s'] [WeakEquivalence s']

/-- The comparison `ξ : RQK ⟶ QRK` extends `Qj` along `j'`: `ξ ∘ j' = Qj`.
Catalogue: ht-con-comparison-weak-equivalence-between-qrx-and-rqx. -/
theorem bifibrantReplacementComparison_fac_left :
    j' ≫ bifibrantReplacementComparison s j j' s' Qj Rs sqQ sqR = Qj := by
  unfold bifibrantReplacementComparison
  simp

/-- The comparison `ξ : RQK ⟶ QRK` lifts `Rs` through `s'`: `s' ∘ ξ = Rs`.
Catalogue: ht-con-comparison-weak-equivalence-between-qrx-and-rqx. -/
theorem bifibrantReplacementComparison_fac_right :
    bifibrantReplacementComparison s j j' s' Qj Rs sqQ sqR ≫ s' = Rs := by
  unfold bifibrantReplacementComparison
  simp

/-- The comparison `ξ : RQK ⟶ QRK` is a weak equivalence as soon as `s` and `j` are.
Catalogue: ht-con-comparison-weak-equivalence-between-qrx-and-rqx. -/
theorem weakEquivalence_bifibrantReplacementComparison
    [WeakEquivalence j'] [WeakEquivalence s] [WeakEquivalence j] :
    WeakEquivalence (bifibrantReplacementComparison s j j' s' Qj Rs sqQ sqR) := by
  have hRs : WeakEquivalence Rs := weakEquivalence_of_precomp_of_fac sqR
  exact weakEquivalence_of_postcomp_of_fac
    (bifibrantReplacementComparison_fac_right s j j' s' Qj Rs sqQ sqR)

/-- The comparison needs no functoriality of the replacements: one may take for `Qj` and `Rs` the
lifts of Diagram 14.4.2 chosen map by map, and `ξ` is still a weak equivalence.
Catalogue: ht-con-comparison-weak-equivalence-between-qrx-and-rqx. -/
theorem weakEquivalence_bifibrantReplacementComparison_of_lifts
    [IsCofibrant QK] [IsFibrant RK]
    [WeakEquivalence j'] [WeakEquivalence s] [WeakEquivalence j] :
    WeakEquivalence (bifibrantReplacementComparison s j j' s'
      (cofibrantReplacementMap j s s') (fibrantReplacementMap s j' j)
      (cofibrantReplacementMap_fac j s s') (fibrantReplacementMap_fac s j' j)) :=
  weakEquivalence_bifibrantReplacementComparison s j j' s' _ _
    (cofibrantReplacementMap_fac j s s') (fibrantReplacementMap_fac s j' j)

end Bifibrant

section Cylinder

variable (Φ : GoodCylinderFunctor C) {U V : C}
  [IsCofibrant U] [IsCofibrant V] (g : U ⟶ V)

/-- The right-hand square of Diagram (15.5.9) commutes:
`Cyl g ∘ (i₀ + i₁) = (i₀ + i₁) ∘ (g ⊔ g)`.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
theorem GoodCylinderFunctor.i_cylMap : (Φ.cylinder U).i ≫ Φ.cylMap g =
    coprod.map g g ≫ (Φ.cylinder V).i := by
  have nat₀ := (Φ.i₀.naturality g).symm
  have nat₁ := (Φ.i₁.naturality g).symm
  ext
  · simpa [GoodCylinderFunctor.cylMap, GoodCylinderFunctor.cylinder] using nat₀
  · simpa [GoodCylinderFunctor.cylMap, GoodCylinderFunctor.cylinder] using nat₁

/-- The projections of the cylinders carry `Cyl g` to `g`: `π ∘ Cyl g = g ∘ π`.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
theorem GoodCylinderFunctor.cylMap_π : Φ.cylMap g ≫ (Φ.cylinder V).π =
    (Φ.cylinder U).π ≫ g := by
  simp [GoodCylinderFunctor.cylinder, GoodCylinderFunctor.cylMap]

/-- The functor to the arrow category that sends `K` to its fold map `K ⊔ K ⟶ K`. -/
noncomputable def foldArrow :
    C ⥤ Arrow C where
  obj K := Arrow.mk (coprod.desc (𝟙 K) (𝟙 K))
  map {K L} g := Arrow.homMk' (f := coprod.desc (𝟙 K) (𝟙 K)) (g := coprod.desc (𝟙 L) (𝟙 L))
    (coprod.map g g) g (by ext <;> simp)
  map_id := fun _ ↦ Arrow.hom_ext _ _ (by simp) (by simp)
  map_comp := fun _ _ ↦ Arrow.hom_ext _ _ (by simp) (by simp)

/-- The first coproduct inclusion `K ⟶ K ⊔ K` as a natural transformation. -/
noncomputable def inlNat :
    𝟭 C ⟶ foldArrow ⋙ Arrow.leftFunc where
  app K := (coprod.inl : K ⟶ K ⨿ K)
  naturality _ _ g := (coprod.inl_map g g).symm

/-- The second coproduct inclusion `K ⟶ K ⊔ K` as a natural transformation. -/
noncomputable def inrNat :
    𝟭 C ⟶ foldArrow ⋙ Arrow.leftFunc where
  app K := (coprod.inr : K ⟶ K ⨿ K)
  naturality _ _ g := (coprod.inr_map g g).symm

/-- The target of the fold map of `K` is `K`, and the identities identify the two
functors. -/
noncomputable def rightNat :
    foldArrow ⋙ Arrow.rightFunc ⟶ 𝟭 C where
  app K := (𝟙 K : K ⟶ K)
  naturality _ _ g := (Category.comp_id g).trans (Category.id_comp g).symm

/-- Good cylinder functors exist: apply a functorial factorization into a cofibration and an
acyclic fibration to the fold maps. In particular `π` is not forced to be an isomorphism.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
theorem nonempty_goodCylinderFunctor
    (D : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    Nonempty (GoodCylinderFunctor C) := by
  -- either end of the cylinder is a section of the projection
  have hsec : ∀ {K Z : C} (j : K ⟶ K ⨿ K) (w : K ⨿ K ⟶ Z) (p : Z ⟶ K),
      j ≫ coprod.desc (𝟙 K) (𝟙 K) = 𝟙 K → w ≫ p = coprod.desc (𝟙 K) (𝟙 K) →
      (j ≫ w) ≫ p ≫ 𝟙 K = 𝟙 K := by
    intro K Z j w p hj hwp
    rw [Category.assoc, Category.comp_id, hwp, hj]
  -- the projection is a weak equivalence
  have hproj : ∀ {K Z : C} (p : Z ⟶ K), weakEquivalences C p → WeakEquivalence (p ≫ 𝟙 K) := by
    intro K Z p hp
    have hp' : WeakEquivalence p := (weakEquivalence_iff p).2 hp
    rwa [Category.comp_id]
  -- the two ends together form a cofibration
  have hends : ∀ {K Z : C} (w : K ⨿ K ⟶ Z), cofibrations C w →
      Cofibration (coprod.desc (coprod.inl ≫ w) (coprod.inr ≫ w)) := by
    intro K Z w hw
    have hw' : Cofibration w := by rwa [cofibration_iff]
    rwa [← coprod.desc_comp, coprod.desc_inl_inr, Category.id_comp]
  exact ⟨{ I := foldArrow ⋙ D.Z
           i₀ := inlNat ≫ Functor.whiskerLeft foldArrow D.i
           i₁ := inrNat ≫ Functor.whiskerLeft foldArrow D.i
           π := Functor.whiskerLeft foldArrow D.p ≫ rightNat
           i₀_π := fun K ↦ hsec coprod.inl (D.i.app (foldArrow.obj K))
             (D.p.app (foldArrow.obj K)) (coprod.inl_desc _ _) D.fac_app
           i₁_π := fun K ↦ hsec coprod.inr (D.i.app (foldArrow.obj K))
             (D.p.app (foldArrow.obj K)) (coprod.inr_desc _ _) D.fac_app
           weakEquivalence_π := fun K _ ↦ hproj (D.p.app (foldArrow.obj K))
             (D.hp (foldArrow.obj K)).2
           cofibration_i := fun K _ ↦ hends (D.i.app (foldArrow.obj K)) (D.hi _) }⟩

end Cylinder

section Approximation

variable {A B : C} {g : A ⟶ B}

/-- The target `QY` of a cofibrant approximation is a cofibrant object.
Catalogue: ht-def-cofibrant-approximation. -/
theorem CofibrantApproximation.isCofibrant_QY
    (apx : CofibrantApproximation g) : IsCofibrant apx.QY := by
  have hQX := apx.isCofibrant_QX
  have hmap := apx.cofibration_map
  exact isCofibrant_of_cofibration apx.map

/-- A cofibrant approximation `g'` of `g` is a weak equivalence exactly when `g` is.
Catalogue: ht-def-cofibrant-approximation. -/
theorem CofibrantApproximation.weakEquivalence_map_iff
    (apx : CofibrantApproximation g) :
    WeakEquivalence apx.map ↔ WeakEquivalence g := by
  have hX := apx.weakEquivalence_qX
  have hY := apx.weakEquivalence_qY
  have key := weakEquivalence_postcomp_iff apx.map apx.qY
  rw [apx.comm, weakEquivalence_precomp_iff] at key
  exact key.symm

/-- If `g` is a cofibration with cofibrant source, then `g` together with identity maps is a
cofibrant approximation of `g`.
Catalogue: ht-def-cofibrant-approximation. -/
theorem CofibrantApproximation.nonempty_of_cofibration
    [IsCofibrant A] [Cofibration g] : Nonempty (CofibrantApproximation g) :=
  ⟨{ QX := A
     QY := B
     map := g
     qX := 𝟙 A
     qY := 𝟙 B
     comm := (Category.comp_id g).trans (Category.id_comp g).symm
     isCofibrant_QX := inferInstance
     cofibration_map := inferInstance
     weakEquivalence_qX := inferInstance, weakEquivalence_qY := inferInstance }⟩

end Approximation

section Resolution

/-- Taking `W = H` gives back the cofibrations of the model category, `C_H = C`.
Catalogue: ht-def-w-cofibration-and-w-cofibrant-object. -/
theorem wCofibrations_weakEquivalences :
    wCofibrations (weakEquivalences C) = cofibrations C := by
  have key : (trivialFibrations C).llp = cofibrations C := llp_eq_of_wfs _ _
  exact key

/-- Taking `W = H`, the W-cofibrant objects are exactly the cofibrant ones.
Catalogue: ht-def-w-cofibration-and-w-cofibrant-object. -/
theorem isWCofibrant_weakEquivalences_iff (K : C) :
    IsWCofibrant (weakEquivalences C) K ↔ IsCofibrant K := by
  unfold IsWCofibrant
  rw [wCofibrations_weakEquivalences, ← cofibration_iff]

/-- Enlarging `H` to `V` shrinks the cofibrations: `C_V ⊆ C` whenever `H ⊆ V`.
Catalogue: ht-def-w-cofibration-and-w-cofibrant-object. -/
theorem wCofibrations_le_cofibrations
    (V : MorphismProperty C) (hV : weakEquivalences C ≤ V) :
    wCofibrations V ≤ cofibrations C := by
  have hle : wCofibrations V ≤ wCofibrations (weakEquivalences C) := by
    intro K L j hj E B p hp
    exact hj p ⟨hp.1, hV _ hp.2⟩
  exact hle.trans_eq wCofibrations_weakEquivalences

/-- The original model structure serves as the `H`-resolution model structure, so the
latter exists.
Catalogue: ht-def-colocalization-model-structure. -/
theorem nonempty_resolutionModelStructure_weakEquivalences : Nonempty
    (ResolutionModelStructure (weakEquivalences C)) :=
  ⟨{ modelCategory := inferInstance
     weakEquivalences_eq := rfl
     cofibrations_eq := (wCofibrations_weakEquivalences (C := C)).symm
     fibrations_eq := rfl }⟩

/-- Two-out-of-three for `V` is necessary for the V-resolution model structure to exist.
Catalogue: ht-def-colocalization-model-structure. -/
theorem ResolutionModelStructure.hasTwoOutOfThreeProperty
    {V : MorphismProperty C} (T : ResolutionModelStructure V) :
    V.HasTwoOutOfThreeProperty := by
  have h := T.modelCategory.cm2
  rw [T.weakEquivalences_eq] at h
  exact h

/-- In the V-resolution model structure, a map is an acyclic fibration when it lies in `F ∩ V`,
and only then.
Catalogue: ht-def-colocalization-model-structure. -/
theorem ResolutionModelStructure.trivialFibrations_eq
    {V : MorphismProperty C} (T : ResolutionModelStructure V) :
    @trivialFibrations C _ T.modelCategory.categoryWithFibrations
      T.modelCategory.categoryWithWeakEquivalences = fibrations C ⊓ V := by
  unfold trivialFibrations
  rw [T.weakEquivalences_eq, T.fibrations_eq]

end Resolution

section FinThree

/-- For maps `l : s ⟶ t` and `r : m ⟶ n` of a preorder, the lifting property holds if
`t ≤ m` follows from `s ≤ m` and `t ≤ n`. -/
private theorem hasLiftingProperty_of_le
    {α : Type} [Preorder α] {s t m n : α} (l : s ⟶ t) (r : m ⟶ n)
    (diag : s ≤ m → t ≤ n → t ≤ m) : HasLiftingProperty l r :=
  ⟨fun {top bot} _ =>
    ⟨⟨CommSq.LiftStruct.mk (homOfLE (diag (leOfHom top) (leOfHom bot))) rfl rfl⟩⟩⟩

/-- Helper, in the other direction: if `l : s ⟶ t` lifts against `r : m ⟶ n` in a preorder, and
`s ≤ m` and `t ≤ n`, then the diagonal of the resulting square shows `t ≤ m`. -/
private theorem le_of_hasLiftingProperty
    {α : Type} [Preorder α] {s t m n : α} (l : s ⟶ t) (r : m ⟶ n)
    [HasLiftingProperty l r] (hsm : s ≤ m) (htn : t ≤ n) : t ≤ m := by
  have sq : CommSq (homOfLE hsm) l r (homOfLE htn) := ⟨rfl⟩
  exact leOfHom sq.lift

/-- On the poset `0 < 1 < 2`, the class `W` consisting of `0 ⟶ 1` and all identities. -/
def finThreeW : MorphismProperty (Fin 3) := fun s t _ => s = t ∨ (s = 0 ∧ t = 1)

/-- In the trivial model structure on `0 < 1 < 2` the weak equivalences are the
isomorphisms, which in a poset are just the identities. -/
abbrev finThreeWeakEquivalences : CategoryWithWeakEquivalences (Fin 3) := ⟨fun s t _ => s = t⟩

/-- In the trivial model structure on `0 < 1 < 2` all maps are fibrations. -/
abbrev finThreeFibrations :
    CategoryWithFibrations (Fin 3) :=
  ⟨⊤⟩

/-- The trivial model structure on `0 < 1 < 2` has all maps as cofibrations. -/
abbrev finThreeCofibrations :
    CategoryWithCofibrations (Fin 3) :=
  ⟨⊤⟩

attribute [local instance] finThreeCofibrations finThreeFibrations finThreeWeakEquivalences

/-- The poset `0 < 1 < 2` with its trivial model structure, where only identities are weak
equivalences and all maps are both cofibrations and fibrations. -/
abbrev finThreeModelCategory :
    ModelCategory (Fin 3) :=
  { categoryWithFibrations := finThreeFibrations, categoryWithCofibrations := finThreeCofibrations
    categoryWithWeakEquivalences := finThreeWeakEquivalences, cm3b := ⟨fun _ _ => trivial⟩
    cm2 :=
      { comp_mem _ _ h h' := h.trans h'
        of_postcomp _ _ h' hc := hc.trans h'.symm
        of_precomp _ _ h hc := h.symm.trans hc }
    cm3a := ⟨fun {A B A' B'} _ _ ret hw =>
      have hsrc : A = A' := le_antisymm (leOfHom ret.i.left) (leOfHom ret.r.left)
      have hmid : A' = B' := hw
      have htgt : B = B' := le_antisymm (leOfHom ret.i.right) (leOfHom ret.r.right)
      (hsrc.trans hmid).trans htgt.symm⟩
    cm3c := ⟨fun _ _ => trivial⟩
    cm4a {s t _ _} l r _ _ _ :=
      have e : s = t := mem_weakEquivalences l
      hasLiftingProperty_of_le l r fun hs _ => e.symm.le.trans hs
    cm4b {_ _ m n} l r _ _ _ :=
      have e : m = n := mem_weakEquivalences r
      hasLiftingProperty_of_le l r fun _ hn => hn.trans e.symm.le
    cm5a := ⟨fun {s _} g => ⟨⟨s, 𝟙 s, g, Category.id_comp g, ⟨trivial, rfl⟩, trivial⟩⟩⟩
    cm5b := ⟨fun {_ t} g => ⟨⟨t, g, 𝟙 t, Category.comp_id g, trivial, ⟨trivial, rfl⟩⟩⟩⟩ }

attribute [local instance]
  finThreeModelCategory

/-- For `W = finThreeW`, the W-cofibrations of `0 < 1 < 2` are exactly the maps other than
`0 ⟶ 1`. -/
theorem wCofibrations_finThreeW_iff {x y : Fin 3} (l : x ⟶ y) :
    wCofibrations finThreeW l ↔ ¬ (x = 0 ∧ y = 1) := by
  constructor
  · intro hl hxy
    obtain ⟨rfl, rfl⟩ := hxy
    have le01 : (0 : Fin 3) ≤ 1 := by decide
    -- a lift of `0 ⟶ 1` against itself would be a map `1 ⟶ 0`
    have := hl (homOfLE le01) ⟨trivial, Or.inr ⟨rfl, rfl⟩⟩
    have bad : (1 : Fin 3) ≤ 0 := le_of_hasLiftingProperty l (homOfLE le01) le_rfl le_rfl
    exact absurd bad (by decide)
  · intro hxy s t r hr
    have check : ∀ k l m n : Fin 3, k ≤ l → ¬ (k = 0 ∧ l = 1) → (m = n ∨ (m = 0 ∧ n = 1)) →
        k ≤ m → l ≤ n → l ≤ m := by decide
    exact hasLiftingProperty_of_le l r (check x y s t (leOfHom l) hxy hr.2)

/-- Two-out-of-three holds for `finThreeW`, the class of the identities and `0 ⟶ 1`. -/
theorem finThreeW_hasTwoOutOfThreeProperty :
    finThreeW.HasTwoOutOfThreeProperty := by
  have h₁ : ∀ k l m : Fin 3, k ≤ l → l ≤ m → (k = l ∨ (k = 0 ∧ l = 1)) →
      (l = m ∨ (l = 0 ∧ m = 1)) → (k = m ∨ (k = 0 ∧ m = 1)) := by decide
  have h₂ : ∀ k l m : Fin 3, k ≤ l → l ≤ m → (l = m ∨ (l = 0 ∧ m = 1)) →
      (k = m ∨ (k = 0 ∧ m = 1)) → (k = l ∨ (k = 0 ∧ l = 1)) := by decide
  have h₃ : ∀ k l m : Fin 3, k ≤ l → l ≤ m → (k = l ∨ (k = 0 ∧ l = 1)) →
      (k = m ∨ (k = 0 ∧ m = 1)) → (l = m ∨ (l = 0 ∧ m = 1)) := by decide
  exact
    { comp_mem u v hu hv := h₁ _ _ _ (leOfHom u) (leOfHom v) hu hv
      of_postcomp u v hv huv := h₂ _ _ _ (leOfHom u) (leOfHom v) hv huv
      of_precomp u v hu huv := h₃ _ _ _ (leOfHom u) (leOfHom v) hu huv }

/-- No endomorphism in `0 < 1 < 2` is the map `0 ⟶ 1`. -/
private theorem finThree_not_zero_one (a : Fin 3) : ¬ (a = 0 ∧ a = 1) := by
  revert a
  decide

end FinThree

section FinThreeResolution

/-- `finThreeW` as the class of weak equivalences of the `finThreeW`-resolution
structure. -/
abbrev finThreeResWeakEquivalences :
    CategoryWithWeakEquivalences (Fin 3) :=
  ⟨finThreeW⟩

/-- As cofibrations of the `finThreeW`-resolution structure, take the W-cofibrations
computed in the trivial structure. -/
abbrev finThreeResCofibrations :
    CategoryWithCofibrations (Fin 3) := ⟨@wCofibrations (Fin 3) _ finThreeModelCategory finThreeW⟩

attribute [local instance] finThreeFibrations finThreeResCofibrations finThreeResWeakEquivalences

/-- The `W`-resolution model structure on `0 < 1 < 2` with `W = finThreeW`. Its weak
equivalences are `0 ⟶ 1` and the identities, its cofibrations are all maps except `0 ⟶ 1`, and
its fibrations are all maps. -/
abbrev finThreeResModelCategory :
    ModelCategory (Fin 3) :=
  { categoryWithFibrations := finThreeFibrations, cm3b := ⟨fun _ _ => trivial⟩
    categoryWithCofibrations := finThreeResCofibrations, cm2 := finThreeW_hasTwoOutOfThreeProperty
    categoryWithWeakEquivalences :=
      finThreeResWeakEquivalences
    cm3a := ⟨fun {A B A' B'} _ _ ret hw =>
      have hsrc : A = A' := le_antisymm (leOfHom ret.i.left) (leOfHom ret.r.left)
      have htgt : B = B' := le_antisymm (leOfHom ret.i.right) (leOfHom ret.r.right)
      by subst hsrc htgt; exact hw⟩
    cm3c :=
      inferInstanceAs (MorphismProperty.IsStableUnderRetracts (MorphismProperty.llp _))
    cm4a {s t _ _} l r _ _ _ :=
      have hne := (wCofibrations_finThreeW_iff l).1 (mem_cofibrations l)
      have e : s = t := (mem_weakEquivalences l : s = t ∨ (s = 0 ∧ t = 1)).resolve_right hne
      hasLiftingProperty_of_le l r fun hs _ => e.symm.le.trans hs
    cm4b l r _ _ _ := mem_cofibrations l r ⟨trivial, mem_weakEquivalences r⟩
    cm5a := ⟨fun {s _} g => ⟨⟨s, 𝟙 s, g, Category.id_comp g,
      ⟨(wCofibrations_finThreeW_iff (𝟙 s)).2 (finThree_not_zero_one s), Or.inl rfl⟩, trivial⟩⟩⟩
    cm5b := ⟨fun {s t} g => by
      rcases Classical.em (s = 0 ∧ t = 1) with hst | hst
      · exact ⟨⟨s, 𝟙 s, g, Category.id_comp g,
          (wCofibrations_finThreeW_iff (𝟙 s)).2 (finThree_not_zero_one s),
          ⟨trivial, Or.inr hst⟩⟩⟩
      · exact ⟨⟨t, g, 𝟙 t, Category.comp_id g, (wCofibrations_finThreeW_iff g).2 hst,
          ⟨trivial, Or.inl rfl⟩⟩⟩⟩ }

end FinThreeResolution

section FinThree

attribute [local instance]
  finThreeModelCategory

/-- A `W`-resolution (colocalization) model structure that differs from the original one. Start
from the trivial model structure on the poset `0 < 1 < 2`, in which the weak equivalences are the
identities and all maps are cofibrations and fibrations, and let `W` consist of the identities
together with `0 ⟶ 1`. Then `H ⊊ W ⊊ ⊤` (`finThreeW_nondegenerate`), the class `C_W` omits only
`0 ⟶ 1`, and `(W, C_W, F)` is a model structure with more weak equivalences than the given one.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.4.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocalization-model-structure. -/
def finThreeResolutionModelStructure :
    ResolutionModelStructure finThreeW :=
  { modelCategory := finThreeResModelCategory, weakEquivalences_eq := rfl
    cofibrations_eq := rfl, fibrations_eq := rfl }

/-- The class `W` of `finThreeResolutionModelStructure` is strictly larger than the class `H` of
weak equivalences of the trivial model structure on `0 < 1 < 2`, since it also contains `0 ⟶ 1`;
and it is strictly smaller than the class of all maps, since it misses `1 ⟶ 2`.
Catalogue: ht-def-colocalization-model-structure. -/
theorem finThreeW_nondegenerate :
    weakEquivalences (Fin 3) < finThreeW ∧ finThreeW < ⊤ := by
  constructor
  · refine lt_of_le_of_ne (fun _ _ _ h => Or.inl h) fun e => ?_
    have le01 : (0 : Fin 3) ≤ 1 := by decide
    have hmem : weakEquivalences (Fin 3) (homOfLE le01) := by
      rw [e]
      exact Or.inr ⟨rfl, rfl⟩
    exact (by decide : ¬ ((0 : Fin 3) = 1)) hmem
  · refine lt_of_le_of_ne le_top fun e => ?_
    have le12 : (1 : Fin 3) ≤ 2 := by decide
    have hmem : finThreeW (homOfLE le12) := by
      rw [e]
      exact trivial
    exact (by decide : ¬ ((1 : Fin 3) = 2 ∨ ((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 1))) hmem

end FinThree

end HomotopicalAlgebra

noncomputable section

namespace HomotopicalAlgebra.TruncatedTypePrep

/-- Injections lift on the left against surjections in `Type`. -/
theorem types_hasLiftingProperty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    HasLiftingProperty j q := by
  classical
  -- use the top map on the image of `j`, and a section of `q` elsewhere
  refine ⟨fun {top bot} sq => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun b =>
      if h : (∃ a, j a = b) then top h.choose else Function.surjInv hq (bot b)) ?_ ?_⟩⟩⟩
  · ext a₀
    have h : ∃ a, j a = j a₀ := ⟨a₀, rfl⟩
    simp [hj h.choose_spec]
  · ext b₀
    by_cases hb : ∃ a, j a = b₀
    · obtain ⟨a₀, rfl⟩ := hb
      have h : ∃ a, j a = j a₀ := ⟨a₀, rfl⟩
      simpa [hj h.choose_spec] using ConcreteCategory.congr_hom sq.w a₀
    · simp [dif_neg hb, Function.surjInv_eq]

/-- If the target of `j` is empty, then `j` lifts on the left against any map. -/
theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [IsEmpty T] : HasLiftingProperty j q :=
  ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun z => isEmptyElim z)
    (by ext z; exact isEmptyElim (j z)) (by ext z; exact isEmptyElim z)⟩⟩⟩

/-- In the (−1)-truncated model structure on `Type`, a map `S ⟶ T` is a weak equivalence
when `S` and `T` are both nonempty or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ => Nonempty S ↔ Nonempty T⟩

/-- In the (−1)-truncated model structure, a map is a fibration when it is surjective or
its source is empty. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ g => IsEmpty S ∨ Function.Surjective g⟩

/-- In the (−1)-truncated model structure, the cofibrations are the injective maps. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {S T : Type} (g : S ⟶ T) :
    weakEquivalences Type g ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {S T : Type} (g : S ⟶ T) :
    fibrations Type g ↔ IsEmpty S ∨ Function.Surjective g :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff {S T : Type} (g : S ⟶ T) :
    cofibrations Type g ↔ Function.Injective g :=
  mono_iff_injective g

/-- Trivial fibrations of the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (g : S ⟶ T)
    (hg : trivialFibrations Type g) : Function.Surjective g := by
  obtain ⟨hfib, hw⟩ := hg
  rcases (trunc_fibrations_iff g).1 hfib with hS | hs
  · intro y
    obtain ⟨x⟩ := ((trunc_weakEquivalences_iff g).1 hw).2 ⟨y⟩
    exact (hS.false x).elim
  · exact hs

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ h h' := Iff.trans h h'
  of_postcomp _ _ h' hc := Iff.trans hc (Iff.symm h')
  of_precomp _ _ h hc := Iff.trans (Iff.symm h) hc

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret hw =>
    ⟨fun ⟨a⟩ => ⟨ret.r.right ((hw.1 ⟨ret.i.left a⟩).some)⟩,
      fun ⟨b⟩ => ⟨ret.r.left ((hw.2 ⟨ret.i.right b⟩).some)⟩⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {A B A' B' u v} ret hv => by
    rcases hv with hE | hS
    · exact Or.inl ⟨fun a => hE.false (ret.i.left a)⟩
    · refine Or.inr fun b => ?_
      obtain ⟨a', ha'⟩ := hS (ret.i.right b)
      refine ⟨ret.r.left a', ?_⟩
      have hsq := ConcreteCategory.congr_hom ret.r.w a'
      have hid := ConcreteCategory.congr_hom ret.retract_right b
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at hsq hid
      rw [hsq, ha', hid]
      rfl⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts :=
  inferInstanceAs
    (MorphismProperty.IsStableUnderRetracts (MorphismProperty.monomorphisms Type))

/-- (−1)-truncated fibrations have the right lifting property against each injection
`j : S ⟶ T` for which `S` is nonempty exactly when `T` is. -/
theorem trunc_hasLiftingProperty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    (hj : Function.Injective j) (hST : Nonempty S ↔ Nonempty T) (hq : fibrations Type q) :
    HasLiftingProperty j q := by
  rcases (trunc_fibrations_iff q).1 hq with hU | hs
  · refine ⟨fun {top bot} sq => ?_⟩
    -- a square over an empty `U` forces `S`, hence `T`, to be empty
    have : IsEmpty T := ⟨fun b => hU.false (top (hST.2 ⟨b⟩).some)⟩
    have hlift : HasLiftingProperty j q := types_hasLiftingProperty_of_isEmpty j q
    exact hlift.sq_hasLift sq
  · exact types_hasLiftingProperty j q hj hs

/-- The lifting axiom CM4a, for trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  have hinj : Function.Injective j := (trunc_cofibrations_iff j).1 (mem_cofibrations j)
  have hne : Nonempty S ↔ Nonempty T :=
    (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
  exact trunc_hasLiftingProperty j q hinj hne (mem_fibrations q)

/-- The lifting axiom CM4b, for cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q := by
  have hinj : Function.Injective j := (trunc_cofibrations_iff j).1 (mem_cofibrations j)
  have hsurj : Function.Surjective q :=
    trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩
  exact types_hasLiftingProperty j q hinj hsurj

/-- `g` and the second projection together give a map `S ⊕ (S × T) ⟶ T`, the second
factor of `g`, which is a (−1)-truncated fibration. -/
theorem trunc_fibration_sumElim {S T : Type} (g : S ⟶ T) :
    fibrations Type
      (TypeCat.ofHom (Sum.elim (fun s => g s) (fun z : S × T => z.2))) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact Or.inl ⟨fun z => z.elim (fun s => hS.false s) (fun w => hS.false w.1)⟩
  · obtain ⟨s₀⟩ := hS
    exact Or.inr fun t => ⟨Sum.inr (s₀, t), rfl⟩

/-- `S` has an element exactly when `S ⊕ (S × T)` has one. -/
theorem nonempty_sum_prod_iff {S T : Type} : Nonempty S ↔ Nonempty (S ⊕ (S × T)) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨Sum.inl s⟩
  · rintro ⟨s | ⟨s, _⟩⟩
    · exact ⟨s⟩
    · exact ⟨s⟩

/-- The factorization axiom CM5a, into a trivial cofibration and then a fibration. -/
instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization (fibrations Type) :=
  ⟨fun {S T} g => ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => g s) (fun z => z.2)), by ext; rfl,
    ⟨(trunc_cofibrations_iff _).mpr Sum.inl_injective,
      nonempty_sum_prod_iff⟩,
    trunc_fibration_sumElim g⟩⟩⟩

/-- Every map factors as a cofibration followed by a trivial fibration (CM5b), through
`X ⊕ Y`. -/
instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {X Y} f => ⟨⟨X ⊕ Y, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun x => f x) id), by ext; rfl,
    (trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨?_, ?_⟩⟩⟩⟩
  · exact Or.inr fun y => ⟨Sum.inr y, rfl⟩
  · exact ⟨fun ⟨z⟩ => ⟨Sum.elim (fun x => f x) id z⟩, fun ⟨y⟩ => ⟨Sum.inr y⟩⟩

/-- `Type` with its (−1)-truncated model structure. The cofibrations are the injective
maps, a map `f : X ⟶ Y` is a weak equivalence when `Nonempty X ↔ Nonempty Y`, and it is a fibration
when it is surjective or `X` is empty (Riehl–Verity, *Elements*, Example C.1.4). -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- In the (−1)-truncated model structure all objects are cofibrant. -/
theorem trunc_isCofibrant (X : Type) : IsCofibrant X := by
  refine (isCofibrant_iff X).2 ⟨(trunc_cofibrations_iff _).2 ?_⟩
  intro a _ _
  exact (initial.to (PEmpty : Type) a).elim

/-- The functor `A ↦ A × Bool`, that is, the tensor `A ⊙ I` for `I = Bool`. -/
def boolCylinder :
    Type ⥤ Type where
  obj T := T × Bool
  map g := TypeCat.ofHom fun z => (g z.1, z.2)

/-- For `ε : Bool`, the end `t ↦ (t, ε)` of the cylinder. -/
def boolCylinderEnd (ε : Bool) :
    𝟭 Type ⟶ boolCylinder where
  app T := TypeCat.ofHom fun t => (t, ε)

/-- The first projection `A × Bool ⟶ A`, collapsing the cylinder. -/
def boolCylinderProj :
    boolCylinder ⟶ 𝟭 Type where
  app T := TypeCat.ofHom Prod.fst

/-- The two ends are jointly injective, so `i₀ + i₁ : S ⊔ S ⟶ S × Bool` is a
monomorphism. -/
theorem mono_boolCylinder (S : Type) : Mono
    (coprod.desc
      (TypeCat.ofHom fun s : S => (s, false)) (TypeCat.ofHom fun s : S => (s, true))) := by
  let ends : S ⊕ S ⟶ S × Bool := TypeCat.ofHom
    (Sum.elim (fun s => (s, false)) (fun s => (s, true)))
  have ends_inj : Function.Injective ends := by
    rintro (s | s) (t | t) hst <;> simp_all [ends]
  have ends_mono : Mono ends := (mono_iff_injective ends).2 ends_inj
  have split :
      coprod.desc
        (TypeCat.ofHom fun s : S => (s, false)) (TypeCat.ofHom fun s : S => (s, true)) =
      (Types.binaryCoproductIso S S).hom ≫ ends := by
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_desc, ← Category.assoc, Types.binaryCoproductIso_inl_comp_hom]
      rfl
    · rw [coprod.inr_desc, ← Category.assoc, Types.binaryCoproductIso_inr_comp_hom]
      rfl
  rw [split]
  infer_instance

/-- The joint inclusion `i₀ + i₁ : S ⊔ S ⟶ S × Bool` of the ends is a cofibration. -/
theorem cofibration_boolCylinder (S : Type) : Cofibration
    (coprod.desc ((boolCylinderEnd false).app S) ((boolCylinderEnd true).app S)) := by
  rw [cofibration_iff]
  exact mono_boolCylinder S

/-- The unique map `Bool ⟶ Unit`; it fails to be a cofibration. -/
def boolToUnit :
    (Bool : Type) ⟶ Unit :=
  TypeCat.ofHom fun _ => ()

end TruncatedTypePrep

open TruncatedTypePrep

attribute [local instance]
  truncWeakEquivalences truncFibrations
  truncCofibrations truncModelCategory

/-- For the (−1)-truncated model structure on `Type`, the assignment `A ↦ A × Bool` is a good
cylinder functor. It is the tensor `A ⊙ I` with the good cylinder `I = Bool` of the unit; `i₀` and
`i₁` are its ends and `π` is the projection. The map `i₀ + i₁ : A ⊔ A ⟶ A × Bool` is injective,
while `π` is a weak equivalence that is not an isomorphism when `A` is nonempty.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 15.5.10.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 3.3.4; May–Sigurdsson,
Parametrized Homotopy Theory, arXiv:math/0411656.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
def boolCylFunctor_prepWitness :
    GoodCylinderFunctor Type where
  I := boolCylinder
  i₀ := boolCylinderEnd false
  i₁ := boolCylinderEnd true
  π := boolCylinderProj
  i₀_π _ := rfl
  i₁_π _ := rfl
  weakEquivalence_π _ _ :=
    (weakEquivalence_iff _).2 ⟨fun ⟨z⟩ => ⟨z.1⟩, fun ⟨t⟩ => ⟨(t, false)⟩⟩
  cofibration_i T _ := cofibration_boolCylinder T

/-- The cylinder `boolCylFunctor_prepWitness` is not the identity cylinder: at `Unit` its
projection `π : Unit × Bool ⟶ Unit` is not injective, hence no isomorphism, and its ends
`i₀, i₁ : Unit ⟶ Unit × Bool` are distinct.
Catalogue: ht-con-comparison-map-cyl-i-from-a-good-cylinder-functor. -/
theorem boolCylFunctor_prepWitness_nondegenerate : ¬ IsIso (boolCylFunctor_prepWitness.π.app Unit) ∧
    boolCylFunctor_prepWitness.i₀.app Unit ≠ boolCylFunctor_prepWitness.i₁.app Unit := by
  constructor
  · intro hiso
    have hmono : Mono (boolCylFunctor_prepWitness.π.app Unit) := inferInstance
    have inj : Function.Injective (boolCylFunctor_prepWitness.π.app Unit) :=
      (mono_iff_injective _).1 hmono
    exact Bool.false_ne_true (congrArg Prod.snd (@inj ((), false) ((), true) rfl))
  · intro heq
    exact Bool.false_ne_true (congrArg Prod.snd (ConcreteCategory.congr_hom heq ()))

/-- A cofibrant approximation, built as in Lemma 15.5.6, of the map `Bool ⟶ Unit`, which is not
injective. Take `QX = Bool` and `qX = 𝟙`, and factor `f ∘ qX` as the cofibration
`Sum.inl : Bool ⟶ Bool ⊕ Unit` and then the acyclic fibration `qY : Bool ⊕ Unit ⟶ Unit`, which is
not an isomorphism.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.5.5.
See more: Malkiewich, Spectra and stable homotopy theory, Definition 5.2.17.
Catalogue: ht-def-cofibrant-approximation. -/
def boolCofibApprox_prepWitness :
    CofibrantApproximation boolToUnit where
  QX := Bool
  QY := Bool ⊕ Unit
  map := TypeCat.ofHom Sum.inl
  qX := 𝟙 _
  qY := TypeCat.ofHom <| Sum.elim (fun _ => ()) id
  comm := by ext
  isCofibrant_QX := trunc_isCofibrant _
  cofibration_map :=
    (cofibration_iff _).mpr <| (trunc_cofibrations_iff _).mpr Sum.inl_injective
  weakEquivalence_qX := by infer_instance
  weakEquivalence_qY :=
    (weakEquivalence_iff _).mpr ⟨fun _ => ⟨()⟩, fun _ => ⟨Sum.inr ()⟩⟩

/-- Since `Bool ⟶ Unit` is not injective, it is not a cofibration; hence
`boolCofibApprox_prepWitness` does not merely approximate a map by itself.
Catalogue: ht-def-cofibrant-approximation. -/
theorem boolCofibApprox_prepWitness_nondegenerate : ¬ cofibrations Type boolToUnit := by
  intro hcof
  exact Bool.false_ne_true ((trunc_cofibrations_iff boolToUnit).1 hcof rfl)

end HomotopicalAlgebra

end

namespace HomotopicalAlgebra

section FinThreeRes

attribute [local instance]
  finThreeModelCategory

/-- A shorter name for `finThreeResolutionModelStructure`,. It is the `W`-resolution model structure of the trivial model structure on `0 < 1 < 2`, where
`W` consists of the identities and `0 ⟶ 1`; here `H ⊊ W ⊊ ⊤` (`finThreeW_nondegenerate`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.1.4.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-colocalization-model-structure. -/
def finThreeRes_prepWitness :
    ResolutionModelStructure finThreeW := finThreeResolutionModelStructure

end FinThreeRes

end HomotopicalAlgebra

