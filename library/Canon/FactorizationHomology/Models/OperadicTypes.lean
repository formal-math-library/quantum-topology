/-
Functors to sets on a topological category with disjoint unions, as maps of operadic nerves.
-/
import Canon.FactorizationHomology.Models.ComponentsMonoidal
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.OperadicNerveMemberTransformation
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian

/-!
# Functors to sets, as maps of operadic nerves

Let `K` be a functor to sets on a topological category `C` with underlying sets that takes the
same value on the morphisms of a path.  It gives a map from the operadic nerve of `C` to the
finite families of sets, the symmetric monoidal ∞-category of sets with disjoint union, which
sends a family `(X_i)` to the family `(K X_i)`.  If `K` takes the disjoint unions of the objects
with a property to disjoint unions of sets, then this map sends coCartesian edges between the
families of such objects to coCartesian edges.

## Main definitions and results

* `InfinityCat.OperadicNerve.Fam.typeFunctor K`: the functor on families.
* `InfinityCat.OperadicNerve.Fam.isConstantOnEdges_typeFunctor`: it is constant on edges.
* `InfinityCat.OperadicNerve.isCoCartesianEdge_toNerve_typeFunctor`: the map of nerves sends
  coCartesian edges to coCartesian edges.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

variable (K : C ⥤ Type)

/-- The family of the values of `K` at the members of a family. -/
abbrev typeObj (X : Fam U hC) : TypeFam :=
  ⟨X.1, fun i => K.obj (X.2 i)⟩

/-- What a morphism of families does with a point of `K X_i`: nothing, or its image under the
morphism of the member. -/
def typeComponent {X Y : Fam U hC} {i : Fin X.1} (c : Component X Y i) (a : K.obj (X.2 i)) :
    Option (typeObj K Y).total :=
  Sum.elim (fun _ => none) (fun p => some ⟨p.1, K.map p.2 a⟩) c

/-- The image of a point lies in the member that the index map names. -/
theorem typeComponent_map_fst {X Y : Fam U hC} (F : X ⟶ Y) (a : (typeObj K X).total) :
    (typeComponent K (F.1 a.1) a.2).map Sigma.fst = Hom.index F a.1 := by
  unfold Hom.index typeComponent
  rcases F.1 a.1 with c | ⟨j, f⟩ <;> rfl

/-- The functor from finite families of objects of `C` to finite families of sets given by a
functor `K` to sets: it sends `(X_i)` to `(K X_i)`. -/
def typeFunctor : Fam U hC ⥤ TypeFam where
  obj := typeObj K
  map F := ⟨(Hom.index F, fun a => typeComponent K (F.1 a.1) a.2), typeComponent_map_fst K F⟩
  map_id X := TypeFam.hom_ext rfl (funext fun a =>
    congrArg (fun t => some (⟨a.1, t⟩ : (typeObj K X).total)) (K.map_id_apply (X := X.2 a.1) a.2))
  map_comp {X Y Z} F G := TypeFam.hom_ext (funext fun i => Hom.index_comp F G i) (funext fun a => by
    change typeComponent K (compComponent (F.1 a.1) G.1) a.2 =
      (typeComponent K (F.1 a.1) a.2).bind fun t => typeComponent K (G.1 t.1) t.2
    rcases F.1 a.1 with c | ⟨j, f⟩
    · rfl
    · change _ = typeComponent K (G.1 j) (K.map f a.2)
      rcases hG : G.1 j with c | ⟨m, g⟩
      · simp [compComponent, typeComponent, hG]
      · simp [compComponent, typeComponent, hG, Sigma.map])

/-- The functor given by `K` sends the edges of the spaces of morphisms to equalities, when
`K` takes the same value on the morphisms of a path. -/
theorem isConstantOnEdges_typeFunctor
    (hK : ∀ ⦃M N : C⦄ (γ : C(stdSimplex ℝ (Fin 2), M ⟶ N)) (t t' : stdSimplex ℝ (Fin 2)),
      K.map (γ t) = K.map (γ t')) :
    CoherentNerve.IsConstantOnEdges (typeFunctor (U := U) (hC := hC) K) := by
  intro X Y e
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  let γ : C(stdSimplex ℝ (Fin 2), (X ⟶ Y)) :=
    TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋1⦌) e
  have key : ∀ t t', (typeFunctor (U := U) (hC := hC) K).map (γ t) =
      (typeFunctor K).map (γ t') := by
    intro t t'
    have hidx : ∀ t', Hom.index (γ t') = Hom.index (γ t) := fun t' =>
      ((isLocallyConstant_hom_index X Y).comp_continuous
        γ.continuous).apply_eq_of_preconnectedSpace t' t
    refine TypeFam.hom_ext (hidx t').symm (funext fun a => ?_)
    obtain ⟨i, c⟩ := a
    change typeComponent K ((γ t).1 i) c = typeComponent K ((γ t').1 i) c
    rcases hF : (γ t).1 i with u | ⟨j, f₀⟩
    · rw [Hom.eq_inl_of_index_eq_none (γ t')
        ((congrFun (hidx t') i).trans (Hom.index_of_eq_inl _ hF))]
    · choose f hf using fun t' => Hom.exists_of_index_eq_some (γ t')
        ((congrFun (hidx t') i).trans (Hom.index_of_eq_inr _ hF))
      let r : Component X Y i → (X.2 i ⟶ Y.2 j) := Sum.elim (fun _ => f₀)
        fun p => if h : p.1 = j then h ▸ p.2 else f₀
      have hr : Continuous r := Continuous.sumElim continuous_const (continuous_sigma fun j' => by
        by_cases h : j' = j
        · subst h
          exact continuous_id.congr fun p => by simp
        · exact (continuous_const (y := f₀)).congr fun p => by simp [h])
      have hfc : Continuous f := by
        have h1 : Continuous fun t' => r ((γ t').1 i) :=
          hr.comp ((continuous_apply i).comp
            ((continuous_subtype_val : Continuous fun G : Hom X Y => G.1).comp γ.continuous))
        exact h1.congr fun t' => by simp [r, hf t']
      have h0 : f₀ = f t := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hF.symm.trans (hf t)))).2
      rw [hf t', h0]
      exact congrArg (fun φ : K.obj (X.2 i) ⟶ K.obj (Y.2 j) =>
        some (⟨j, φ c⟩ : (typeObj K Y).total)) (hK ⟨f, hfc⟩ t t')
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  exact key _ _

/-- A point of the disjoint union of the values of `K` at the members of a push is the image of
exactly one point of the disjoint union of the values at the members of the family, when `K`
takes these disjoint unions to disjoint unions of sets. -/
theorem existsUnique_typeFunctor_pushHom (X : Fam U hC) {l : ℕ} (α : Fin X.1 → Option (Fin l))
    (Y : Fin l → C) (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
    (hY : ∀ j, IsDisjointUnion U (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j) (inc j))
    (hbij : ∀ j, Function.Bijective
      fun c : Σ i : {i : Fin X.1 // α i = some j}, K.obj (X.2 i) => K.map (inc j c.1) c.2)
    (y : ((typeFunctor K).obj (ofFn U hC Y)).total) :
    ∃! x, ((typeFunctor K).map (pushHom X α Y inc hY)).1.2 x = some y := by
  obtain ⟨j, c⟩ := y
  obtain ⟨⟨i, a⟩, ha⟩ := (hbij j).2 c
  have hval : ∀ (i : {i : Fin X.1 // α i = some j}) (a : K.obj (X.2 i.1)),
      typeComponent K ((pushHom X α Y inc hY).1 i.1) a =
        some (⟨j, K.map (inc j i) a⟩ : (typeObj K (ofFn U hC Y)).total) := fun i a => by
    rw [pushHom_apply_of_eq_some X α Y inc hY i.2]
    rfl
  refine ⟨⟨i.1, a⟩, (hval i a).trans ?_, ?_⟩
  · exact congrArg (fun z => some (⟨j, z⟩ : (typeObj K (ofFn U hC Y)).total)) ha
  · rintro ⟨i', a'⟩ h'
    have h' : typeComponent K ((pushHom X α Y inc hY).1 i') a' =
        some (⟨j, c⟩ : (typeObj K (ofFn U hC Y)).total) := h'
    have h1 := (typeComponent_map_fst K (pushHom X α Y inc hY) ⟨i', a'⟩).symm.trans
      (congrArg (Option.map Sigma.fst) h')
    rw [index_pushHom] at h1
    have h2 := Option.some.inj ((hval ⟨i', h1⟩ a').symm.trans h')
    have h3 : (⟨⟨i', h1⟩, a'⟩ : Σ i : {i : Fin X.1 // α i = some j}, K.obj (X.2 i)) = ⟨i, a⟩ :=
      (hbij j).1 ((eq_of_heq (Sigma.mk.inj h2).2).trans ha.symm)
    cases h3
    rfl

end Fam

open Fam in
/-- Let `K` be a functor to sets that is constant on paths and takes the disjoint unions of
finite families of objects with the property `P` to disjoint unions of sets.  Then the map of
nerves given by `K` sends an edge between families of such objects that is coCartesian among
these families to a coCartesian edge of the finite families of sets. -/
theorem isCoCartesianEdge_toNerve_typeFunctor (K : C ⥤ Type)
    (hK : CoherentNerve.IsConstantOnEdges (typeFunctor (U := U) (hC := hC) K)) (P : C → Prop)
    (hempty : ∃ S₀ : C, P S₀ ∧ IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, P A → P B → ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      P S ∧ IsBinaryDisjointUnion U A B S inl inr)
    (hbij : ∀ (ι : Type) (M : ι → C) (S : C) (inc : ∀ i, M i ⟶ S),
      IsDisjointUnion U M S inc →
      Function.Bijective fun c : Σ i, K.obj (M i) => K.map (inc c.1) c.2)
    (e : (memberSubcomplex U hC P : SSet.{1}) _⦋1⦌)
    (he : IsCoCartesianEdge ((memberSubcomplex U hC P).ι ≫ proj U hC) e) :
    IsCoCartesianEdge TypeFam.proj ((toNerve hK).app _ e.1) := by
  obtain ⟨ε, hε⟩ := e
  obtain ⟨X, Y, F, rfl⟩ := exists_edge_eq ε
  have hX : ∀ i, P (X.2 i) := by
    have h : (OperadicNerve U hC).δ 1 (edge F) ∈ (memberSubcomplex U hC P).obj (op ⦋0⦌) :=
      (memberSubcomplex U hC P).map (SimplexCategory.δ 1).op hε
    rw [δ_one_edge] at h
    have h' := (vertex_mem_fullSubcomplex_iff _).1 h
    rw [Set.mem_ofPred_eq, family_vertex] at h'
    exact h'
  choose Y' inc hYP hY using fun j : Fin Y.1 =>
    exists_isDisjointUnion hC P hempty hsum {i : Fin X.1 // Hom.index F i = some j}
      (fun i => X.2 i) fun i => hX i
  have key : ∀ G : Fam U hC, G = X ∨ G = ofFn U hC Y' → ∀ j, P (G.2 j) := by
    rintro G (rfl | rfl) j
    · exact hX j
    · exact hYP j
  have hmem : edge (pushHom X (Hom.index F) Y' inc hY) ∈
      (memberSubcomplex U hC P).obj (op ⦋1⦌) := fun v => key _ (family_map_edge _ v)
  obtain ⟨g, g', γ₁, γ₂, hg, h₁, h₁', h₂, h₂'⟩ :=
    CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex
      (indexFunctor U hC) (isConstantOnEdges_indexFunctor U hC) (proj U hC)
      (fun _ _ => rfl) _ (pushHom X (Hom.index F) Y' inc hY)
      (isStrictlyCoCartesian_pushHom X _ Y' inc hY) F (𝟙 _) (𝟙 _) (Category.id_comp _)
      (Category.id_comp _) ((Category.comp_id _).trans (index_pushHom X _ Y' inc hY)) hmem hε he
  have hinv : ∀ {Z : Fam U hC} (h : Z ⟶ Z) (γ : (sHom Z Z) _⦋1⦌),
      (sHom Z Z).δ 1 γ = homEquiv' Z Z (𝟙 Z) → (sHom Z Z).δ 0 γ = homEquiv' Z Z h →
      (typeFunctor K).map h = 𝟙 _ := fun {Z} h γ e1 e0 => by
    have h' := hK γ
    rw [e1, e0, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
    exact h'.symm.trans ((typeFunctor K).map_id Z)
  change IsCoCartesianEdge TypeFam.proj ((toNerve hK).app _ (edge F))
  rw [toNerve_app_edge, ← hg, Functor.map_comp]
  exact TypeFam.isCoCartesianEdge_of_bijective _ (TypeFam.existsUnique_comp_of_inverse _ _
    ((typeFunctor K).map g')
    (existsUnique_typeFunctor_pushHom K X _ Y' inc hY fun j => hbij _ _ _ _ (hY j))
    (((typeFunctor K).map_comp g g').symm.trans (hinv _ γ₁ h₁ h₁'))
    (((typeFunctor K).map_comp g' g).symm.trans (hinv _ γ₂ h₂ h₂')))

end OperadicNerve

end InfinityCat
