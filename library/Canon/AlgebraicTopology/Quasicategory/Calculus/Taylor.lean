import Canon.AlgebraicTopology.Quasicategory.Calculus.Cube

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

/-- An object of `Fin^i`, the category of finite sets and injections: a finite subset of `ℕ`.
See more: Lurie, Higher Algebra, Construction 6.1.1.18.
Catalogue: ht-con-goodwillie-s-s-pointed-cone-construction. -/
structure FinInj : Type u where
  /-- The underlying finite set. -/
  set : Finset ℕ

/-- `Fin^i`: the morphisms are the injective maps.
See more: Lurie, Higher Algebra, Construction 6.1.1.18.
Catalogue: ht-con-goodwillie-s-s-pointed-cone-construction. -/
instance : Category.{u} FinInj.{u} where
  Hom S T := ULift.{u} {f : S.set → T.set // Function.Injective f}
  id _ := ⟨⟨id, Function.injective_id⟩⟩
  comp f g := ⟨⟨g.down.1 ∘ f.down.1, g.down.2.comp f.down.2⟩⟩

/-- The cube `N(P(Fin k)) ⟶ N(Fin^i)`, `U ↦ U ⊆ ℕ`, inclusions to inclusions.
See more: Lurie, Higher Algebra, Construction 6.1.1.18.
Catalogue: ht-con-goodwillie-s-s-pointed-cone-construction. -/
def FinInj.cubeIncl (k : ℕ) : cube.{u} k ⟶ nerve FinInj.{u} :=
  nerveMap
    { obj U := ⟨U.down.map Fin.valEmbedding⟩
      map {U V} h := ⟨⟨fun x ↦ ⟨x.1, Finset.map_subset_map.2 (leOfHom h : U ≤ V) x.2⟩,
        fun _ _ hxy ↦ Subtype.ext (congrArg Subtype.val hxy :)⟩⟩
      map_id _ := rfl
      map_comp _ _ := rfl }

/-- Goodwillie's `S`-pointed cone `(X, S) ↦ C_S(X)`: `C_∅ = id`, `C_S(X)` is final for `|S| = 1`,
and `C_S(X)` is the colimit of `C_U(X)` over `U ⊆ S`, `|U| ≤ 1` (so `C_S(X)` for `|S| = 2` is the
unreduced suspension of `X`).
See more: Lurie, Higher Algebra, Construction 6.1.1.18.
Catalogue: ht-con-goodwillie-s-s-pointed-cone-construction. -/
structure PointedConeFunctor (C : SSet.{u}) where
  /-- The functor `(X, S) ↦ C_S(X)`. -/
  obj : C ⊗ nerve FinInj.{u} ⟶ C
  obj_empty : lift (𝟙 C) (const (nerveEquiv.symm (⟨∅⟩ : FinInj.{u})) : C ⟶ nerve FinInj.{u}) ≫
    obj = 𝟙 C
  isFinal (x : C _⦋0⦌) (S : FinInj.{u}) (hS : S.set.card = 1) :
    IsHomTerminal C (obj.app (op ⦋0⦌) (x, nerveEquiv.symm S))
  isStronglyCocartesian (k : ℕ) (x : C _⦋0⦌) :
    IsStronglyCocartesianCube (lift (const x) (FinInj.cubeIncl k) ≫ obj)

/-- The diagram `(S, F) ↦ F ∘ C_S` on `P([n]) × Fun(C, D)`.
See more: Lurie, Higher Algebra, Construction 6.1.1.22.
Catalogue: ht-con-goodwillie-s-t-n-operator. -/
noncomputable def PointedConeFunctor.precomp {C : SSet.{u}} (J : PointedConeFunctor C) (n : ℕ)
    (D : SSet.{u}) : cube.{u} (n + 1) ⊗ (ihom C).obj D ⟶ (ihom C).obj D :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ FinInj.cubeIncl (n + 1)) ≫ J.obj)
    (snd _ _ ≫ snd _ _) ≫ (ihom.ev C).app D)

/-- Goodwillie's `T_n`: `(T_n F)(X) = lim_{∅ ≠ S ⊆ [n]} F(C_S(X))`, with the natural map
`θ : F ⟶ T_n F` induced by `F = F ∘ C_∅ ⟶ F ∘ C_S`. The cone `legs` is pinned at both ends on all
of `N({∅ ≠ S ⊆ [n]}) × Fun(C, D)` (at `0` it is `T_n`, at `1` the diagram `(S, F) ↦ F ∘ C_S`), so it
is a natural transformation and `T_n` on edges is the limit-induced functor.
See more: Lurie, Higher Algebra, Construction 6.1.1.22.
Catalogue: ht-con-goodwillie-s-t-n-operator. -/
structure TnOperator {C : SSet.{u}} (J : PointedConeFunctor C) (n : ℕ) (D : SSet.{u}) where
  /-- The functor `F ↦ T_n F`. -/
  obj : (ihom C).obj D ⟶ (ihom C).obj D
  /-- The natural cone `T_n F ⟶ F ∘ C_S`, `∅ ≠ S ⊆ [n]`. -/
  legs : Δ[1] ⊗ (nerve (Set.ofPred fun U : ULift.{u} (Finset (Fin (n + 1))) ↦ U.down.Nonempty) ⊗
    (ihom C).obj D) ⟶ (ihom C).obj D
  /-- The natural transformation `θ : F ⟶ T_n F`. -/
  θ : Δ[1] ⊗ (ihom C).obj D ⟶ (ihom C).obj D
  θ_zero : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ θ = 𝟙 _
  θ_one : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ θ = obj
  legs_zero : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ legs = snd _ _ ≫ obj
  legs_one : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ legs =
    nerveIncl (Set.ofPred fun U : ULift.{u} (Finset (Fin (n + 1))) ↦ U.down.Nonempty) ▷ _ ≫
      J.precomp n D
  isLimit (F : ((ihom C).obj D) _⦋0⦌) :
    let A := Set.ofPred fun U : ULift.{u} (Finset (Fin (n + 1))) ↦ U.down.Nonempty
    let p := nerveIncl A ≫ lift (𝟙 _) (const F) ≫ J.precomp n D
    ∃ e : (coneSpace p) _⦋1⦌, coneApex ((coneSpace p).δ 1 e) = F ∧
      legsMap (coneLegs ((coneSpace p).δ 1 e)) = prodNerveMap (coneShape A ⟨∅⟩
        fun U _ ↦ Finset.empty_subset U.down) ≫ lift (𝟙 _) (const F) ≫ J.precomp n D ∧
      coneApex ((coneSpace p).δ 0 e) = obj.app _ F ∧
      legsMap (coneLegs ((coneSpace p).δ 0 e)) = Δ[1] ◁ lift (𝟙 _) (const F) ≫ legs ∧
      IsLimitCone ((coneSpace p).δ 0 e) ∧
      (pullback.snd _ _ : coneSpace p ⟶ _).app _ e = yonedaEquiv (lift (𝟙 Δ[1]) (const F) ≫ θ)

/-- Goodwillie's `P_n F`: a colimit of `F ⟶ T_n F ⟶ T_n T_n F ⟶ ⋯`, the first map `θ_F` and each
next one `T_n` of the previous (`P_n F` is `coconeApex cocone`).
See more: Lurie, Higher Algebra, Construction 6.1.1.27.
Catalogue: ht-con-goodwillie-s-n-excisive-approximation. -/
structure TnOperator.Approximation {C D : SSet.{u}} {J : PointedConeFunctor C} {n : ℕ}
    (T : TnOperator J n D) (F : ((ihom C).obj D) _⦋0⦌) where
  /-- The sequence `k ↦ T_n^k F`. -/
  seq : seqIndex.{u} ⟶ (ihom C).obj D
  seq_edge (k : ℕ) : seq.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE
      (show (⟨k⟩ : ULift.{u} ℕ) ≤ ⟨k + 1⟩ from k.le_succ))) =
    ((fun G : (ihom C).obj D ⟶ (ihom C).obj D ↦ G ≫ T.obj)^[k] (𝟙 _)).app (op ⦋1⦌)
      (yonedaEquiv (lift (𝟙 Δ[1]) (const F) ≫ T.θ))
  /-- The colimit cocone, with apex `P_n F`. -/
  cocone : (coconeSpace seq) _⦋0⦌
  isColimit : IsColimitCocone cocone

/-- The Taylor tower `⋯ ⟶ P_2 F ⟶ P_1 F ⟶ P_0 F` of `F`, under `F`: a cone with apex `F` over
`N(ℕ)ᵒᵖ` whose `k`-th leg exhibits a `k`-excisive approximation.
See more: Lurie, Higher Algebra, §6.1.2, unnumbered (introductory construction).
See more: Lurie, Higher Algebra, §6.1, prose after Theorem 6.1.1.10 is previewed.
Catalogue: ht-con-goodwillie-taylor-tower. -/
structure TaylorTower {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) where
  /-- The tower `k ↦ P_k F`. -/
  tower : nerve (ULift.{u} ℕᵒᵈ) ⟶ (ihom C).obj D
  /-- The maps `F ⟶ P_k F`. -/
  cone : (coneSpace tower) _⦋0⦌
  apex_eq : coneApex cone = F
  isApprox (k : ℕ) : ∃ c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌,
    IsExcisiveApproximation k c ∧ coconeEdge c = yonedaEquiv (lift (𝟙 Δ[1])
      (const (nerveEquiv.symm (⟨OrderDual.toDual k⟩ : ULift.{u} ℕᵒᵈ))) ≫ legsMap (coneLegs cone))

/-- The canonical map `F ⟶ lim_n P_n F`: a map of cones from the Taylor tower to a limit cone.
See more: Lurie, Higher Algebra, Remark 6.1.0.4.
Catalogue: ht-con-canonical-map-from-a-functor-to-the-limit-of-its-taylor-towe. -/
structure TaylorTower.LimitMap {C D : SSet.{u}} {F : ((ihom C).obj D) _⦋0⦌}
    (t : TaylorTower F) where
  /-- The limit `lim_n P_n F`. -/
  limit : (coneSpace t.tower) _⦋0⦌
  isLimit : IsLimitCone limit
  /-- The map of cones; its apex is `F ⟶ lim_n P_n F`. -/
  map : (coneSpace t.tower) _⦋1⦌
  map_src : (coneSpace t.tower).δ 1 map = t.cone
  map_tgt : (coneSpace t.tower).δ 0 map = limit

/-- `Exc^n_*(C, D)`: the full subcategory of `Fun(C, D)` on the `n`-excisive `1`-reduced functors.
See more: Lurie, Higher Algebra, Definition 6.1.2.1.
Catalogue: ht-def-exc-n-c-d-the-category-of-reduced-n-excisive-functors. -/
noncomputable def excReduced (n : ℕ) (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦ IsNExcisive n (homOfVertex F) ∧ IsNReduced 1 (homOfVertex F)

/-- `F` is *`n`-homogeneous*: `n`-excisive and `n`-reduced.
See more: Lurie, Higher Algebra, Definition 6.1.2.1.
See more: Lurie, Higher Algebra, §6.1, prose discussing principal fibrations (before Remark 6.1.0.5).
Catalogue: ht-def-n-homogeneous-functor-goodwillie-calculus. -/
def IsHomogeneousOfDegree (n : ℕ+) {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  IsNExcisive n F ∧ IsNReduced n F

/-- `Homog^n(C, D)`: the full subcategory of `Fun(C, D)` on the `n`-homogeneous functors.
See more: Lurie, Higher Algebra, Definition 6.1.2.1.
Catalogue: ht-def-homog-n-c-d-the-category-of-n-homogeneous-functors. -/
noncomputable def homog (n : ℕ+) (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦ IsHomogeneousOfDegree n (homOfVertex F)

/-- `ν : Fun(C, D) ⟶ Fun(C_*, D)`, composition with the forgetful `C_* = t ↓ C ⟶ C` (`t` a final
vertex); it carries `Exc^n` and `Homog^n` into `Exc^n(C_*, D)` and `Homog^n(C_*, D)`.
See more: Lurie, Higher Algebra, Remark 6.1.2.10.
See more: Lurie, Higher Algebra, §6.1.2, unnumbered (before Proposition 6.1.2.11).
Catalogue: ht-con-restriction-of-excisive-and-homogeneous-functors-along-the-f. -/
noncomputable def restrictPointed {C : SSet.{u}} (t : C _⦋0⦌) (D : SSet.{u}) :
    (ihom C).obj D ⟶ (ihom (comma (yonedaEquiv.symm t : Δ[0] ⟶ C) (𝟙 C))).obj D :=
  (MonoidalClosed.pre (comma.toProd _ _ ≫ snd _ _)).app D

end SSet
