/-
Tests of the infinity-category of bimodules between two associative algebra objects.
-/
import Canon.InfinityCat.BimoduleCategory
import Canon.Lemmas.FoundationalLemmas.BimoduleActions
import Canon.Lemmas.FoundationalLemmas.BimoduleSimplices.MapsInto
import Canon.Models.FoundationalLemmas.BimoduleWitness
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.CompositeIso
import Canon.Lemmas.InfinityCat.TruthValuesBimodule
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal
import Canon.Lemmas.InfinityCat.TypesMovingEdge

/-!
# Tests of bimodule categories

* General properties: a bimodule category is an infinity-category; every algebra is a bimodule
  over itself, and a bimodule only over itself; an object carries a left action of the first
  algebra and a right action of the second, with two ways to act from both sides that are
  filled by simplices with a common long edge; the category does not depend on the chosen
  pullback along the cut functor.
* A real example: in the symmetric monoidal infinity-category of truth values with disjunction,
  the algebras are the truth values, and the `P`-`Q`-bimodules are exactly the truth values `R`
  implied by `P` and by `Q`; the maps of bimodules are the implications.  Thus there are two
  `False`-`False`-bimodules, one `True`-`False`-bimodule, and `False` is no
  `True`-`False`-bimodule.
* A noncommutative example: in the types with the cartesian product the permutations of three
  letters act on themselves from the left and the trivial monoid from the right.  The left action
  is the product in the order of the cells, not the reversed one, and the sides cannot be
  exchanged.
* Morphisms: every simplex of a bimodule category is constant at the two algebras at the ends.
  In the types with disjoint union, which are not thin, the constant map of `Bool` to `true`
  gives a map between two `Bool`-`Bool`-bimodules that moves the algebras, and it is not a
  morphism of the bimodule category.
-/

namespace InfinityCat.BimoduleCategorySanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

open SymmetricMonoidalInfinityCategory

variable {S : SymmetricMonoidalInfinityCategory.{u}}

/-- The interval `[1]`, as a family of one object of the simplex category. -/
abbrev I₁ : Fin 1 → SimplexCategory :=
  fun _ => ⦋1⦌

/-! ### General properties -/

/-- The bimodule category is an infinity-category. -/
theorem quasicategory_bimod (A B : S.AssociativeAlgebraObject) :
    Quasicategory (S.bimoduleCategory A B : SSet.{u}) :=
  inferInstance

/-- Every algebra is a bimodule over itself on both sides. -/
theorem regular_mem (A : S.AssociativeAlgebraObject) :
    homVertexEquiv _ _ (NDelta.overProj.{u} I₁ ≫ A.1) ∈
      (S.bimoduleCategory A A).obj (op ⦋0⦌) := by
  refine (homVertexEquiv_mem_bimoduleCategory_iff S A A _).2 ⟨⟨?_, fun e _ hi => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, A.2.1, Category.comp_id]
  · exact A.2.2 _ (isCoCartesianEdge_id _) hi
  all_goals rw [← Category.assoc, NDelta.endpoint_comp_overProj, Category.id_comp]

/-- The regular bimodule of `A` is an `A'`-`B'`-bimodule only if both `A'` and `B'` are `A`. -/
theorem eq_of_regular_mem {A A' B' : S.AssociativeAlgebraObject}
    (h : homVertexEquiv _ _ (NDelta.overProj.{u} I₁ ≫ A.1) ∈
      (S.bimoduleCategory A' B').obj (op ⦋0⦌)) : A' = A ∧ B' = A := by
  obtain ⟨-, h0, h1⟩ := (homVertexEquiv_mem_bimoduleCategory_iff S A' B' _).1 h
  rw [← Category.assoc, NDelta.endpoint_comp_overProj, Category.id_comp] at h0 h1
  exact ⟨Subtype.ext h0.symm, Subtype.ext h1.symm⟩

/-- A map of the simplex category, as a map of `Δ¹`. -/
def hom₁ {k l : ℕ} (g : ⦋k⦌ ⟶ ⦋l⦌) :
    DeltaN.of.{u} (fun _ : Fin 1 => ⦋k⦌) ⟶ DeltaN.of.{u} (fun _ : Fin 1 => ⦋l⦌) :=
  fun _ => g

/-- A simplex of the interval, as an object over it. -/
abbrev simp₁ {k : ℕ} (x : ⦋k⦌ ⟶ ⦋1⦌) : (Over (DeltaN.of.{u} I₁))ᵒᵖ :=
  op (Over.mk (hom₁.{u} x))

/-- A map of simplices of the interval. -/
abbrev simpHom {k l : ℕ} {x : ⦋k⦌ ⟶ ⦋1⦌} {y : ⦋l⦌ ⟶ ⦋1⦌} (g : ⦋l⦌ ⟶ ⦋k⦌) (h : g ≫ x = y) :
    simp₁.{u} x ⟶ simp₁.{u} y :=
  (Over.homMk (hom₁.{u} g) (funext fun _ => h)).op

/-- The vertex of the simplicial set of simplices of the interval given by a simplex. -/
abbrev pt₁ {k : ℕ} (x : ⦋k⦌ ⟶ ⦋1⦌) : (NDelta.over.{u} I₁) _⦋0⦌ :=
  ComposableArrows.mk₀ (simp₁.{u} x)

/-- An object of the category of `A`-`B`-bimodules has a left action of `A`: over the simplex
`0 ≤ 0 ≤ 1` it gives an object of `S^⊗` over two points whose first coordinate is `A` and whose
second coordinate is the object `M` acted on, by coCartesian edges over the two cells, and an
edge from it to `M` over the multiplication of the two points. -/
theorem exists_leftAction (A B : S.AssociativeAlgebraObject)
    (M : NDelta.over.{u} I₁ ⟶ S.deltaTotal)
    (hM : homVertexEquiv _ _ M ∈ (S.bimoduleCategory A B).obj (op ⦋0⦌)) :
    ∃ e e₁ e₂ : S.deltaTotal _⦋1⦌,
      IsCoCartesianEdge S.deltaProj e₁ ∧ IsCoCartesianEdge S.deltaProj e₂ ∧
      S.deltaTotal.δ 1 e₁ = S.deltaTotal.δ 1 e ∧ S.deltaTotal.δ 1 e₂ = S.deltaTotal.δ 1 e ∧
      S.deltaTotal.δ 0 e₁ = A.1.app _ (NDelta.corolla.{u} 1) ∧
      S.deltaTotal.δ 0 e₂ = M.app _ (pt₁.{u} (𝟙 ⦋1⦌)) ∧
      S.deltaTotal.δ 0 e = M.app _ (pt₁.{u} (𝟙 ⦋1⦌)) ∧
      S.deltaProj.app _ e₁ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 0).edge ∧
      S.deltaProj.app _ e₂ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 1).edge ∧
      NDelta.IsActiveEdge (S.deltaProj.app _ e) := by
  obtain ⟨hA, h0, -⟩ := (homVertexEquiv_mem_bimoduleCategory_iff S A B M).1 hM
  let x : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0
  let f₁ : simp₁.{u} x ⟶ simp₁.{u} (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :=
    simpHom (SimplexCategory.mkOfSucc 0) (by ext i; fin_cases i <;> rfl)
  let f₂ : simp₁.{u} x ⟶ simp₁.{u} (𝟙 ⦋1⦌) :=
    simpHom (SimplexCategory.mkOfSucc 1) (by ext i; fin_cases i <;> rfl)
  let f : simp₁.{u} x ⟶ simp₁.{u} (𝟙 ⦋1⦌) :=
    simpHom (SimplexCategory.δ 1) (by ext i; fin_cases i <;> rfl)
  have hproj : ∀ (e : (NDelta.over.{u} I₁) _⦋1⦌),
      S.deltaProj.app _ (M.app _ e) = (NDelta.overProj.{u} I₁).app _ e := fun e =>
    congrArg (fun φ => φ.app _ e) hA.1
  have hco : ∀ {y : (Over (DeltaN.of.{u} I₁))ᵒᵖ} (g : simp₁.{u} x ⟶ y),
      DeltaN.IsInert g.unop.left →
        IsCoCartesianEdge S.deltaProj (M.app _ (ComposableArrows.mk₁ g)) := fun g hg =>
    hA.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ g) hg
  have hs : ∀ {y : (Over (DeltaN.of.{u} I₁))ᵒᵖ} (g : simp₁.{u} x ⟶ y),
      S.deltaTotal.δ 1 (M.app _ (ComposableArrows.mk₁ g)) =
        M.app _ (pt₁.{u} x) := fun g =>
    (δ_naturality_apply M 1 _).symm.trans (congrArg (M.app _) (ComposableArrows.ext₀ rfl))
  have ht : ∀ {y : (Over (DeltaN.of.{u} I₁))ᵒᵖ} (g : simp₁.{u} x ⟶ y),
      S.deltaTotal.δ 0 (M.app _ (ComposableArrows.mk₁ g)) =
        M.app (op ⦋0⦌) (ComposableArrows.mk₀ y : (NDelta.over.{u} I₁) _⦋0⦌) := fun g =>
    (δ_naturality_apply M 0 _).symm.trans (congrArg (M.app _) (ComposableArrows.ext₀ rfl))
  refine ⟨M.app _ (ComposableArrows.mk₁ f), M.app _ (ComposableArrows.mk₁ f₁),
    M.app _ (ComposableArrows.mk₁ f₂), hco f₁ (DeltaN.isInert_cellHom _ fun _ => 0),
    hco f₂ (DeltaN.isInert_cellHom _ fun _ => 1), (hs f₁).trans (hs f).symm,
    (hs f₂).trans (hs f).symm, ?_, ht f₂, ht f, ?_, ?_, ?_⟩
  · refine (ht f₁).trans ?_
    rw [← h0]
    exact congrArg (M.app _)
      (nerveMap_app_mk₀ (DeltaN.endpointFunctor.{u} 0).op (op (DeltaN.corolla.{u} 1))).symm
  · exact (hproj _).trans (ComposableArrows.ext₁ rfl rfl rfl)
  · exact (hproj _).trans (ComposableArrows.ext₁ rfl rfl rfl)
  · exact (congrArg NDelta.IsActiveEdge (hproj _)).mpr fun _ => ⟨rfl, rfl⟩

/-- The two actions commute: the two ways to act from both sides, over the simplex
`0 ≤ 0 ≤ 1 ≤ 1`, are filled by two triangles with the same long edge to the object acted on. -/
theorem exists_commuting_actions (A B : S.AssociativeAlgebraObject)
    (M : NDelta.over.{u} I₁ ⟶ S.deltaTotal)
    (hM : homVertexEquiv _ _ M ∈ (S.bimoduleCategory A B).obj (op ⦋0⦌)) :
    ∃ σ τ : S.deltaTotal _⦋2⦌, S.deltaTotal.δ 1 σ = S.deltaTotal.δ 1 τ ∧
      S.deltaTotal.δ 0 (S.deltaTotal.δ 0 σ) = M.app _ (pt₁.{u} (𝟙 ⦋1⦌)) ∧
      S.deltaProj.app _ (S.deltaTotal.δ 2 σ) ≠ S.deltaProj.app _ (S.deltaTotal.δ 2 τ) := by
  obtain ⟨hA, -, -⟩ := (homVertexEquiv_mem_bimoduleCategory_iff S A B M).1 hM
  let y : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0 ≫ SimplexCategory.σ 1
  let l : simp₁.{u} y ⟶ simp₁.{u} (SimplexCategory.σ (1 : Fin 2)) :=
    simpHom (SimplexCategory.δ 1) (by ext i; fin_cases i <;> rfl)
  let r : simp₁.{u} y ⟶ simp₁.{u} (SimplexCategory.σ (0 : Fin 2)) :=
    simpHom (SimplexCategory.δ 2) (by ext i; fin_cases i <;> rfl)
  let l' : simp₁.{u} (SimplexCategory.σ (1 : Fin 2)) ⟶ simp₁.{u} (𝟙 ⦋1⦌) :=
    simpHom (SimplexCategory.δ 1) (by ext i; fin_cases i <;> rfl)
  let r' : simp₁.{u} (SimplexCategory.σ (0 : Fin 2)) ⟶ simp₁.{u} (𝟙 ⦋1⦌) :=
    simpHom (SimplexCategory.δ 1) (by ext i; fin_cases i <;> rfl)
  have hlr : l ≫ l' = r ≫ r' := by
    apply Quiver.Hom.unop_inj
    refine Over.OverMorphism.ext (funext fun _ => ?_)
    ext i
    fin_cases i <;> rfl
  let c : (NDelta.over.{u} I₁) _⦋2⦌ := ComposableArrows.mk₂ l l'
  let d : (NDelta.over.{u} I₁) _⦋2⦌ := ComposableArrows.mk₂ r r'
  have hδ : ∀ (i : Fin 3) (z : (NDelta.over.{u} I₁) _⦋2⦌),
      S.deltaTotal.δ i (M.app _ z) = M.app _ ((NDelta.over.{u} I₁).δ i z) := fun i z =>
    (δ_naturality_apply M i z).symm
  have hδ' : ∀ (i : Fin 2) (z : (NDelta.over.{u} I₁) _⦋1⦌),
      S.deltaTotal.δ i (M.app _ z) = M.app _ ((NDelta.over.{u} I₁).δ i z) := fun i z =>
    (δ_naturality_apply M i z).symm
  have hp : ∀ z : (NDelta.over.{u} I₁) _⦋1⦌,
      S.deltaProj.app _ (M.app _ z) = (NDelta.overProj.{u} I₁).app _ z := fun z =>
    congrArg (fun φ => φ.app _ z) hA.1
  let el : (NDelta.over.{u} I₁) _⦋1⦌ := ComposableArrows.mk₁ l
  let er : (NDelta.over.{u} I₁) _⦋1⦌ := ComposableArrows.mk₁ r
  have e1 : (NDelta.over.{u} I₁).δ 1 c = (NDelta.over.{u} I₁).δ 1 d :=
    (nerve.δ₁_mk₂_eq l l').trans ((congrArg ComposableArrows.mk₁ hlr).trans
      (nerve.δ₁_mk₂_eq r r').symm)
  refine ⟨M.app _ c, M.app _ d, (hδ 1 c).trans ((congrArg (M.app _) e1).trans (hδ 1 d).symm),
    ?_, ?_⟩
  · refine (congrArg (S.deltaTotal.δ 0) (hδ 0 c)).trans ((hδ' 0 _).trans ?_)
    exact congrArg (M.app _) (ComposableArrows.ext₀ rfl)
  · intro h
    have h2 : (NDelta.overProj.{u} I₁).app _ el = (NDelta.overProj.{u} I₁).app _ er := by
      refine (hp el).symm.trans (Eq.trans ?_ (hp er))
      have el' : S.deltaTotal.δ 2 (M.app _ c) = M.app _ el :=
        (hδ 2 c).trans (congrArg (M.app _) (nerve.δ₂_mk₂_eq l l'))
      have er' : S.deltaTotal.δ 2 (M.app _ d) = M.app _ er :=
        (hδ 2 d).trans (congrArg (M.app _) (nerve.δ₂_mk₂_eq r r'))
      exact (congrArg _ el').symm.trans (h.trans (congrArg _ er'))
    have h3 : hom₁.{u} (SimplexCategory.δ (1 : Fin 4)) = hom₁.{u} (SimplexCategory.δ 2) :=
      congrArg Quiver.Hom.unop (eq_of_heq (congr_arg_heq
        (fun s : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 => s.hom) h2))
    exact absurd (congrArg (fun g : ⦋2⦌ ⟶ ⦋3⦌ => g.toOrderHom 1) (congrFun h3 0)) (by decide)

/-- A bimodule determines the algebras that act on it. -/
theorem eq_of_mem_of_mem {A A' B B' : S.AssociativeAlgebraObject}
    (M : NDelta.over.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ S.deltaTotal)
    (h : homVertexEquiv _ _ M ∈ (S.bimoduleCategory A B).obj (op ⦋0⦌))
    (h' : homVertexEquiv _ _ M ∈ (S.bimoduleCategory A' B').obj (op ⦋0⦌)) : A = A' ∧ B = B' :=
  have hM := (homVertexEquiv_mem_bimoduleCategory_iff S A B M).1 h
  have hM' := (homVertexEquiv_mem_bimoduleCategory_iff S A' B' M).1 h'
  ⟨Subtype.ext (hM.2.1.symm.trans hM'.2.1), Subtype.ext (hM.2.2.symm.trans hM'.2.2)⟩

/-- A map from a simplicial set into the category of `A`-`B`-bimodules is a map to the space of
functors that is constant over the base and at both ends and has algebras as values at vertices. -/
theorem range_le_iff (A B : S.AssociativeAlgebraObject) {K : SSet.{u}}
    (g : K ⟶ (ihom (NDelta.over.{u} fun _ : Fin 1 => ⦋1⦌)).obj S.deltaTotal) :
    Subcomplex.range g ≤ S.bimoduleCategory A B ↔
      g ≫ (ihom _).map S.deltaProj =
          SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌)) ∧
        g ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} 0)).app S.deltaTotal =
          SSet.const (homVertexEquiv _ _ A.1) ∧
        g ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} 1)).app S.deltaTotal =
          SSet.const (homVertexEquiv _ _ B.1) ∧
        ∀ v : K _⦋0⦌, IsDeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) S.deltaProj
          ((homVertexEquiv _ _).symm (g.app _ v)) :=
  FoundationalLemmas.BimoduleSimplices.range_le_bimoduleCategory_iff A B g

/-- A simplex of the category of `A`-`B`-bimodules restricts to a degenerate simplex at each end: a
morphism of bimodules is the identity on the two algebras. -/
theorem ι_comp_pre_endpoint (A B : S.AssociativeAlgebraObject) :
    (S.bimoduleCategory A B).ι ≫
        (MonoidalClosed.pre (NDelta.endpoint.{u} 0)).app S.deltaTotal =
      SSet.const (homVertexEquiv _ _ A.1) ∧
    (S.bimoduleCategory A B).ι ≫
        (MonoidalClosed.pre (NDelta.endpoint.{u} 1)).app S.deltaTotal =
      SSet.const (homVertexEquiv _ _ B.1) := by
  have h₀ : S.bimoduleCategory A B ≤
      fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} 0)).app S.deltaTotal)
        (homVertexEquiv _ _ A.1) := inf_le_left.trans inf_le_right
  have h₁ : S.bimoduleCategory A B ≤
      fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} 1)).app S.deltaTotal)
        (homVertexEquiv _ _ B.1) := inf_le_right
  refine ⟨?_, ?_⟩
  · rw [← Subcomplex.homOfLE_ι h₀, Category.assoc, fibre_ι_comp]
    rfl
  · rw [← Subcomplex.homOfLE_ι h₁, Category.assoc, fibre_ι_comp]
    rfl

section Invariance

variable {C : SSet.{u}} {t : C ⟶ S.total} {p : C ⟶ NDelta.{u} 1}

/-- The objects of the bimodule category can be computed in any pullback of `S` along the cut
functor: through the isomorphism with the chosen one they are the algebras over the simplices
of the interval with the given ends. -/
theorem mem_iff_of_isPullback (sq : IsPullback t p S.proj (NDelta.cut.{u} 1))
    (A B : S.AssociativeAlgebraObject) (M : NDelta.over.{u} I₁ ⟶ C) :
    homVertexEquiv _ _ (M ≫ sq.isoPullback.hom) ∈ (S.bimoduleCategory A B).obj (op ⦋0⦌) ↔
      IsDeltaAlg (NDelta.overProj.{u} I₁) p M ∧
        NDelta.endpoint.{u} 0 ≫ M = A.1 ≫ sq.isoPullback.inv ∧
        NDelta.endpoint.{u} 1 ≫ M = B.1 ≫ sq.isoPullback.inv := by
  have h : sq.isoPullback.hom ≫ S.deltaProj = p := sq.isoPullback_hom_snd
  have h' : sq.isoPullback.symm.hom ≫ p = S.deltaProj := sq.isoPullback_inv_snd
  rw [homVertexEquiv_mem_bimoduleCategory_iff]
  simp only [← Category.assoc, Iso.eq_comp_inv]
  refine and_congr_left' ⟨fun hM => ?_, fun hM => IsDeltaAlg.comp_iso_over _ h hM⟩
  simpa using IsDeltaAlg.comp_iso_over sq.isoPullback.symm h' hM

end Invariance

/-! ### The truth values -/

open PropFam

/-- The symmetric monoidal infinity-category of truth values with disjunction. -/
noncomputable abbrev truth : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨nerve PropFam.{u}, PropFam.proj.{u}, PropFam.isSymmetricMonoidal_proj⟩

/-- The square that pulls the truth values back along the cut functor. -/
theorem sq₁ : IsPullback (pullback.fst _ _) truth.{u}.deltaProj PropFam.proj.{u}
    (NDelta.cut.{u} 1) :=
  IsPullback.of_hasPullback _ _

/-- A truth value, as an associative algebra object. -/
noncomputable abbrev truthAlg (P : Prop) : truth.{u}.AssociativeAlgebraObject :=
  ⟨constAlg sq₁.{u} P, (PropFam.isDeltaAlg_id_iff sq₁.{u} _).2 ⟨P, rfl⟩⟩

/-- A truth value implied by `P` and by `Q` is a `P`-`Q`-bimodule. -/
theorem bimodAlg_mem {P R Q : Prop} (hP : P → R) (hQ : Q → R) :
    homVertexEquiv _ _ (bimodAlg sq₁.{u} hP hQ) ∈
      (truth.{u}.bimoduleCategory (truthAlg.{u} P) (truthAlg.{u} Q)).obj (op ⦋0⦌) :=
  (homVertexEquiv_mem_bimoduleCategory_iff _ _ _ _).2
    ⟨isDeltaAlg_boxAlg sq₁.{u} _, endpoint_zero_comp_bimodAlg sq₁.{u} hP hQ,
      endpoint_one_comp_bimodAlg sq₁.{u} hP hQ⟩

/-- Every `P`-`Q`-bimodule of truth values is a truth value implied by `P` and by `Q`. -/
theorem exists_eq_bimodAlg_of_mem {P Q : Prop}
    (M : NDelta.over.{u} I₁ ⟶ truth.deltaTotal)
    (hM : homVertexEquiv _ _ M ∈
      (truth.{u}.bimoduleCategory (truthAlg.{u} P) (truthAlg.{u} Q)).obj (op ⦋0⦌)) :
    ∃ (R : Prop) (hP : P → R) (hQ : Q → R), M = bimodAlg sq₁.{u} hP hQ := by
  obtain ⟨h, h0, h1⟩ := (homVertexEquiv_mem_bimoduleCategory_iff _ _ _ M).1 hM
  exact exists_eq_bimodAlg sq₁.{u} M h h0 h1

/-- The objects of the category of `P`-`Q`-bimodules of truth values are in bijection with the
truth values implied by `P` and by `Q`. -/
theorem nonempty_vertices_equiv (P Q : Prop) :
    Nonempty ({R : Prop // (P → R) ∧ (Q → R)} ≃
      (truth.{u}.bimoduleCategory (truthAlg.{u} P) (truthAlg.{u} Q) : SSet.{u}) _⦋0⦌) := by
  refine ⟨Equiv.ofBijective (fun R => ⟨_, bimodAlg_mem R.2.1 R.2.2⟩) ⟨?_, ?_⟩⟩
  · intro R R' h
    exact Subtype.ext (bimodAlg_injective sq₁.{u}
      ((homVertexEquiv _ _).injective (congrArg Subtype.val h)))
  · rintro ⟨x, hx⟩
    obtain ⟨M, rfl⟩ := (homVertexEquiv _ _).surjective x
    obtain ⟨R, hP, hQ, rfl⟩ := exists_eq_bimodAlg_of_mem M hx
    exact ⟨⟨R, hP, hQ⟩, rfl⟩

/-- The truth value `True` is a `True`-`False`-bimodule. -/
theorem true_mem_true_false :
    homVertexEquiv _ _ (bimodAlg sq₁.{u} (P := True) (R := True) (Q := False) id False.elim) ∈
      (truth.{u}.bimoduleCategory (truthAlg.{u} True) (truthAlg.{u} False)).obj (op ⦋0⦌) :=
  bimodAlg_mem _ _

/-- The same bimodule is neither a `False`-`True`-bimodule nor a `True`-`True`-bimodule: the
sides matter. -/
theorem true_not_mem_true_true :
    homVertexEquiv _ _ (bimodAlg sq₁.{u} (P := True) (R := True) (Q := False) id False.elim) ∉
      (truth.{u}.bimoduleCategory (truthAlg.{u} True) (truthAlg.{u} True)).obj (op ⦋0⦌) := fun h =>
  (iff_of_eq (constAlg_injective sq₁.{u}
    ((endpoint_one_comp_bimodAlg sq₁.{u} _ _).symm.trans
      ((homVertexEquiv_mem_bimoduleCategory_iff _ _ _ _).1 h).2.2))).2 trivial

/-- There is exactly one `True`-`False`-bimodule of truth values. -/
theorem eq_true_of_mem_true_false (M : NDelta.over.{u} I₁ ⟶ truth.{u}.deltaTotal)
    (hM : homVertexEquiv _ _ M ∈
      (truth.{u}.bimoduleCategory (truthAlg.{u} True) (truthAlg.{u} False)).obj (op ⦋0⦌)) :
    M = bimodAlg sq₁.{u} (P := True) (R := True) (Q := False) id False.elim := by
  obtain ⟨R, hP, hQ, rfl⟩ := exists_eq_bimodAlg_of_mem M hM
  obtain rfl : R = True := eq_true (hP trivial)
  rfl

/-- There are two different `False`-`False`-bimodules of truth values. -/
theorem exists_ne_false_false :
    ∃ M N : NDelta.over.{u} I₁ ⟶ truth.{u}.deltaTotal, M ≠ N ∧
      homVertexEquiv _ _ M ∈
        (truth.{u}.bimoduleCategory (truthAlg.{u} False) (truthAlg.{u} False)).obj (op ⦋0⦌) ∧
      homVertexEquiv _ _ N ∈
        (truth.{u}.bimoduleCategory (truthAlg.{u} False) (truthAlg.{u} False)).obj (op ⦋0⦌) :=
  ⟨bimodAlg sq₁.{u} (R := True) False.elim False.elim,
    bimodAlg sq₁.{u} (R := False) False.elim False.elim,
    fun h => (iff_of_eq (bimodAlg_injective sq₁.{u} h)).1 trivial,
    bimodAlg_mem _ _, bimodAlg_mem _ _⟩

/-- The map from the interval to the category of `P`-`Q`-bimodules given by an implication
between two of them: a map of bimodules. -/
theorem exists_edge {P R R' Q : Prop} (hP : P → R) (hQ : Q → R) (h : R → R') :
    ∃ e : (truth.{u}.bimoduleCategory (truthAlg.{u} P) (truthAlg.{u} Q) : SSet.{u}) _⦋1⦌,
      ((truth.{u}.bimoduleCategory (truthAlg.{u} P) (truthAlg.{u} Q) : SSet.{u}).δ 1 e).1 =
          homVertexEquiv _ _ (bimodAlg sq₁.{u} hP hQ) ∧
        ((truth.{u}.bimoduleCategory (truthAlg.{u} P) (truthAlg.{u} Q) : SSet.{u}).δ 0 e).1 =
          homVertexEquiv _ _ (bimodAlg sq₁.{u} (fun x => h (hP x)) (fun x => h (hQ x))) := by
  let g := MonoidalClosed.curry (bimodChain sq₁.{u} hP hQ h)
  have hv : ∀ r : Fin 2, (homVertexEquiv _ _).symm (g.app _ (stdSimplex.obj₀Equiv.symm r)) =
      boxAlg sq₁.{u} _ (![bimodPred.{u} P R Q, bimodPred.{u} P R' Q] r)
        ((Fin.forall_fin_two (p := fun r => ∀ ξ ξ', DeltaN.BoxLE ξ ξ' →
            ![bimodPred.{u} P R Q, bimodPred.{u} P R' Q] r ξ →
              ![bimodPred.{u} P R Q, bimodPred.{u} P R' Q] r ξ')).2
          ⟨bimodPred_mono hP hQ, bimodPred_mono (h ∘ hP) (h ∘ hQ)⟩ r) := fun r => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
    exact lift_const_comp_chainMap sq₁.{u} _ _ _ _ r
  have hend : ∀ i : Fin 2, g ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} i)).app _ =
      SSet.const (homVertexEquiv _ _ (constAlg sq₁.{u} (if i = 0 then P else Q))) := fun i => by
    rw [MonoidalClosed.curry_pre_app, endpoint_whiskerRight_comp_bimodChain,
      curry_fst_comp]
  have hrange : Subcomplex.range g ≤
      truth.{u}.bimoduleCategory (truthAlg.{u} P) (truthAlg.{u} Q) := by
    refine le_inf (le_inf (le_inf (range_le_fibre _ _ g ?_) (range_le_fullSubcomplex g fun v => ?_))
      (range_le_fibre _ _ g (hend 0))) (range_le_fibre _ _ g (hend 1))
    · rw [← MonoidalClosed.curry_natural_right]
      exact (congrArg MonoidalClosed.curry (chainMap_comp sq₁.{u} _ _ _ _)).trans curry_fst_comp
    · obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      change IsDeltaAlg _ _ ((homVertexEquiv _ _).symm _)
      rw [hv r]
      exact isDeltaAlg_boxAlg sq₁.{u} _
  refine ⟨⟨yonedaEquiv g, hrange _ ⟨_, rfl⟩⟩, ?_, ?_⟩
  · refine ((yonedaEquiv_symm_app_zero (yonedaEquiv g)).symm.trans ?_ : _ = _)
    rw [Equiv.symm_apply_apply, ← Equiv.symm_apply_eq]
    exact hv 0
  · refine ((yonedaEquiv_symm_app_one (yonedaEquiv g)).symm.trans ?_ : _ = _)
    rw [Equiv.symm_apply_apply, ← Equiv.symm_apply_eq]
    exact hv 1
where
  curry_fst_comp {O C : SSet.{u}} {A : O ⟶ C} :
      MonoidalClosed.curry (fst O (Δ[1] : SSet.{u}) ≫ A) = SSet.const (homVertexEquiv _ _ A) := by
    apply SSet.hom_ext
    intro ⟨⟨k⟩⟩
    rfl

/-- There is a map of `False`-`False`-bimodules between two different bimodules, so the morphisms
are not only the identities. -/
theorem exists_edge_between_different :
    ∃ e : (truth.{u}.bimoduleCategory (truthAlg.{u} False) (truthAlg.{u} False) : SSet.{u}) _⦋1⦌,
      ((truth.{u}.bimoduleCategory (truthAlg.{u} False) (truthAlg.{u} False) : SSet.{u}).δ 1 e).1 ≠
        ((truth.{u}.bimoduleCategory (truthAlg.{u} False) (truthAlg.{u} False)
          : SSet.{u}).δ 0 e).1 := by
  obtain ⟨e, h₁, h₀⟩ := exists_edge.{u} (P := False) (R := False) (R' := True) (Q := False)
    False.elim False.elim fun _ => trivial
  refine ⟨e, fun h => ?_⟩
  rw [h₁, h₀] at h
  exact (iff_of_eq (bimodAlg_injective sq₁.{u} ((homVertexEquiv _ _).injective h))).2 trivial

/-! ### Types with disjoint union -/

section Types

open TypeFam

/-- The symmetric monoidal infinity-category of types with the disjoint union. -/
noncomputable abbrev types : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨nerve TypeFam, TypeFam.proj, TypeFam.isSymmetricMonoidal_proj⟩

/-- The square that pulls the types back along the cut functor. -/
theorem sqT : IsPullback (pullback.fst _ _) types.deltaProj TypeFam.proj (NDelta.cut.{1} 1) :=
  IsPullback.of_hasPullback _ _

/-- The type `Bool`, as an associative algebra object for the disjoint union. -/
noncomputable abbrev boolAlg : types.AssociativeAlgebraObject :=
  ⟨constMap (Φ := DeltaN.cut 1) sqT Bool (𝟭 _), isDeltaAlg_constMap sqT Bool (𝟭 _)⟩

/-- The map of algebras over the simplices of the interval given by the constant map of `Bool`
to `true`. -/
noncomputable abbrev movingEdge :
    ((ihom (NDelta.over.{1} I₁)).obj types.deltaTotal) _⦋1⦌ :=
  yonedaEquiv (MonoidalClosed.curry
    (movingMap (Φ := DeltaN.cut 1) sqT (Over.forget (DeltaN.of.{1} I₁)).op))

/-- The constant map at `Bool` is a `Bool`-`Bool`-bimodule, and the map from it to itself by the
constant map of `Bool` to `true`, which moves the two algebras, is not a morphism of the
category of `Bool`-`Bool`-bimodules. -/
theorem movingEdge_not_mem :
    homVertexEquiv _ _ (constMap (Φ := DeltaN.cut 1) sqT Bool
        (Over.forget (DeltaN.of.{1} I₁)).op) ∈
      (types.bimoduleCategory boolAlg boolAlg).obj (op ⦋0⦌) ∧
    movingEdge ∉ (types.bimoduleCategory boolAlg boolAlg).obj (op ⦋1⦌) := by
  refine ⟨(homVertexEquiv_mem_bimoduleCategory_iff _ _ _ _).2
    ⟨isDeltaAlg_constMap sqT Bool _, nerveMap_comp_constMap sqT Bool _ _,
      nerveMap_comp_constMap sqT Bool _ _⟩, fun h => ?_⟩
  let g := MonoidalClosed.curry
    (movingMap (Φ := DeltaN.cut 1) sqT (Over.forget (DeltaN.of.{1} I₁)).op)
  have hm : Subcomplex.range g ≤ types.bimoduleCategory boolAlg boolAlg := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact h
  have h0 : g ≫ (MonoidalClosed.pre (NDelta.endpoint.{1} 0)).app _ =
      SSet.const (homVertexEquiv _ _ boolAlg.1) := by
    rw [← Subcomplex.lift_ι g hm, Category.assoc, (ι_comp_pre_endpoint _ _).1, comp_const]
  rw [MonoidalClosed.curry_pre_app, ← curry_fst_comp_eq_const] at h0
  have h1 := (whiskerRight_comp_movingMap sqT _ (DeltaN.endpointFunctor.{1} 0).op).symm.trans
    (MonoidalClosed.curry_injective h0)
  exact movingMap_ne (Φ := DeltaN.cut 1) sqT
    ((DeltaN.endpointFunctor.{1} 0).op ⋙ (Over.forget (DeltaN.of.{1} I₁)).op)
    (j := op (DeltaN.corolla.{1} 1))
    ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos (DeltaN.numCells_corolla.{1} 1).symm⟩ h1

end Types

/-! ### Monoids in the types with the cartesian product -/

section Monoids

open FoundationalLemmas

/-- An object of the category of `A`-`B`-bimodules has a right action of `B`: over `0 ≤ 1 ≤ 1`
an object over two points whose first coordinate is the object `M` acted on and whose second is
`B`, with an edge over the multiplication to `M`. -/
theorem exists_rightAction (A B : S.AssociativeAlgebraObject)
    (M : NDelta.over.{u} I₁ ⟶ S.deltaTotal)
    (hM : homVertexEquiv _ _ M ∈ (S.bimoduleCategory A B).obj (op ⦋0⦌)) :
    ∃ e e₁ e₂ : S.deltaTotal _⦋1⦌,
      IsCoCartesianEdge S.deltaProj e₁ ∧ IsCoCartesianEdge S.deltaProj e₂ ∧
      S.deltaTotal.δ 1 e₁ = S.deltaTotal.δ 1 e ∧ S.deltaTotal.δ 1 e₂ = S.deltaTotal.δ 1 e ∧
      S.deltaTotal.δ 0 e₁ = M.app _ (pt₁.{u} (𝟙 ⦋1⦌)) ∧
      S.deltaTotal.δ 0 e₂ = B.1.app _ (NDelta.corolla.{u} 1) ∧
      S.deltaTotal.δ 0 e = M.app _ (pt₁.{u} (𝟙 ⦋1⦌)) ∧
      S.deltaProj.app _ e₁ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 0).edge ∧
      S.deltaProj.app _ e₂ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 1).edge ∧
      NDelta.IsActiveEdge (S.deltaProj.app _ e) :=
  BimoduleActions.exists_rightAction A B hM

/-- The object underlying a family over the simplices of the interval: its value at the
interval. -/
abbrev underlyingObject (M : NDelta.over.{u} I₁ ⟶ S.deltaTotal) : S.deltaTotal _⦋0⦌ :=
  M.app _ (pt₁.{u} (𝟙 ⦋1⦌))

/-- The object underlying an associative algebra: its value at one cell. -/
abbrev algebraObject (A : S.AssociativeAlgebraObject) : S.deltaTotal _⦋0⦌ :=
  A.1.app _ (NDelta.corolla.{u} 1)

/-- The pair `(x, y)` has an edge over the multiplication to `z`: an object over two cells with
coordinates `x` and `y`, in this order, and an active edge from it to `z`. -/
def MultipliesTo (x y z : S.deltaTotal _⦋0⦌) : Prop :=
  ∃ e e₁ e₂ : S.deltaTotal _⦋1⦌,
    IsCoCartesianEdge S.deltaProj e₁ ∧ IsCoCartesianEdge S.deltaProj e₂ ∧
    S.deltaTotal.δ 1 e₁ = S.deltaTotal.δ 1 e ∧ S.deltaTotal.δ 1 e₂ = S.deltaTotal.δ 1 e ∧
    S.deltaTotal.δ 0 e₁ = x ∧ S.deltaTotal.δ 0 e₂ = y ∧ S.deltaTotal.δ 0 e = z ∧
    S.deltaProj.app _ e₁ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 0).edge ∧
    S.deltaProj.app _ e₂ = (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => 1).edge ∧
    NDelta.IsActiveEdge (S.deltaProj.app _ e)

/-- Two different ways to multiply three factors down to the underlying object of `M` have a
common long edge. -/
def ActionsCommute (M : NDelta.over.{u} I₁ ⟶ S.deltaTotal) : Prop :=
  ∃ σ τ : S.deltaTotal _⦋2⦌, S.deltaTotal.δ 1 σ = S.deltaTotal.δ 1 τ ∧
    S.deltaTotal.δ 0 (S.deltaTotal.δ 0 σ) = underlyingObject M ∧
    S.deltaProj.app _ (S.deltaTotal.δ 2 σ) ≠ S.deltaProj.app _ (S.deltaTotal.δ 2 τ)

/-- The three laws in brief: `A` acts from the left, `B` from the right, and the actions
commute. -/
theorem exists_actions (A B : S.AssociativeAlgebraObject)
    (M : NDelta.over.{u} I₁ ⟶ S.deltaTotal)
    (hM : homVertexEquiv _ _ M ∈ (S.bimoduleCategory A B).obj (op ⦋0⦌)) :
    MultipliesTo (algebraObject A) (underlyingObject M) (underlyingObject M) ∧
      MultipliesTo (underlyingObject M) (algebraObject B) (underlyingObject M) ∧
      ActionsCommute M :=
  ⟨exists_leftAction A B M hM, exists_rightAction A B M hM, exists_commuting_actions A B M hM⟩

/-- In every object the units act trivially up to homotopy: inserting a unit and then acting,
on either side, bounds a triangle with the degenerate edge of the object acted on. -/
theorem exists_unit_triangles (M : NDelta.over.{u} I₁ ⟶ S.deltaTotal) (i : Fin 2) :
    ∃ σ : S.deltaTotal _⦋2⦌,
      S.deltaTotal.δ 0 σ = M.app (op ⦋1⦌) (ComposableArrows.mk₁
        (simpHom.{u} (x := SimplexCategory.σ i) (y := 𝟙 ⦋1⦌) (SimplexCategory.δ 1)
          (by ext a; fin_cases i <;> fin_cases a <;> rfl))) ∧
      S.deltaTotal.δ 1 σ = S.deltaTotal.σ 0 (M.app _ (pt₁.{u} (𝟙 ⦋1⦌))) := by
  obtain ⟨σ, -, h0, h1⟩ := BimoduleActions.exists_unit_triangle (M := M) (SimplexCategory.σ i)
    (by ext a; fin_cases i <;> fin_cases a <;> rfl)
  exact ⟨σ, h0, h1⟩

/-- In every object the two ways to bracket three factors bound two triangles with a common long
edge, so multiplication and the two actions associate up to homotopy. -/
theorem exists_assoc_triangles (M : NDelta.over.{u} I₁ ⟶ S.deltaTotal) (y : ⦋3⦌ ⟶ ⦋1⦌) :
    ∃ σ τ : S.deltaTotal _⦋2⦌, S.deltaTotal.δ 1 σ = S.deltaTotal.δ 1 τ ∧
      S.deltaTotal.δ 2 σ =
        BimoduleActions.edge M (BimoduleActions.face (x := y) (SimplexCategory.δ 1) rfl) ∧
      S.deltaTotal.δ 0 σ = BimoduleActions.edge M
        (BimoduleActions.face (x := SimplexCategory.δ 1 ≫ y) (SimplexCategory.δ 1) rfl) ∧
      S.deltaTotal.δ 2 τ =
        BimoduleActions.edge M (BimoduleActions.face (x := y) (SimplexCategory.δ 2) rfl) ∧
      S.deltaTotal.δ 0 τ = BimoduleActions.edge M
        (BimoduleActions.face (x := SimplexCategory.δ 2 ≫ y) (SimplexCategory.δ 1) rfl) :=
  BimoduleActions.exists_assoc_triangles y

/-- A monoid acting from the left and a monoid acting from the right on a set, all three inside
one monoid, give an object of the bimodule category of their algebras. -/
theorem biset_mem (D : BimoduleWitness.Data) :
    homVertexEquiv _ _ D.obj ∈
      (BimoduleWitness.types.bimoduleCategory (D.alg 0) (D.alg 1)).obj (op ⦋0⦌) :=
  D.obj_mem_bimoduleCategory

/-- In the object of such data an element acts from the right by the product in that order, and
the algebra at an end multiplies by the product of the monoid. -/
theorem biset_products (D : BimoduleWitness.Data) {m h g g' : D.W} (hm : m ∈ D.P 0 1)
    (hh : h ∈ D.P 1 1) (i : Fin 2) (hg : g ∈ D.P i i) (hg' : g' ∈ D.P i i) :
    (∃ w : BimoduleWitness.Pair D (SimplexCategory.σ 1),
      w.el 0 = m ∧ w.el 1 = h ∧ w.image = m * h) ∧
    ∃ w : BimoduleWitness.Pair D (SimplexCategory.const ⦋2⦌ ⦋1⦌ i),
      w.el 0 = g ∧ w.el 1 = g' ∧ w.image = g * g' :=
  ⟨D.rightAction hm hh, D.algMul i hg hg'⟩

/-- A noncommutative example: the permutations of three letters act on themselves from the
left and the trivial monoid from the right.  This is an object for the algebra of permutations
on the left and the trivial one on the right, and for neither the exchanged nor the doubled
algebras. -/
theorem perm_mem_and_not_mem :
    let D := BimoduleWitness.permData
    homVertexEquiv _ _ D.obj ∈
        (BimoduleWitness.types.bimoduleCategory (D.alg 0) (D.alg 1)).obj (op ⦋0⦌) ∧
      homVertexEquiv _ _ D.obj ∉
        (BimoduleWitness.types.bimoduleCategory (D.alg 1) (D.alg 0)).obj (op ⦋0⦌) ∧
      homVertexEquiv _ _ D.obj ∉
        (BimoduleWitness.types.bimoduleCategory (D.alg 0) (D.alg 0)).obj (op ⦋0⦌) :=
  ⟨BimoduleWitness.permData.obj_mem_bimoduleCategory, BimoduleWitness.permData_obj_not_mem_swap,
    BimoduleWitness.permData_obj_not_mem_left_twice⟩

/-- In this object the edge that acts from the left is the map of families whose value at a
permutation `g` in the first cell and `m` in the second is `g * m`, which differs from `m * g`
for two transpositions: the left action is not that of the opposite monoid. -/
theorem perm_leftAction :
    let D := BimoduleWitness.permData
    let x := SimplexCategory.σ (0 : Fin 2)
    (pullback.fst BimoduleWitness.types.proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
        (D.obj.app (op ⦋1⦌) (ComposableArrows.mk₁ (BimoduleWitness.activeEdge x) :
          (NDelta.over.{1} BimoduleActions.interval) _⦋1⦌)) =
      ComposableArrows.mk₁ (BimoduleWitness.hom D (BimoduleWitness.activeEdge x)) ∧
    ∃ (g m : Equiv.Perm (Fin 3)) (w : BimoduleWitness.Pair D x),
      w.el 0 = g ∧ w.el 1 = m ∧ w.image = g * m ∧ w.image ≠ m * g := by
  refine ⟨BimoduleWitness.permData.obj_app_fst _, ?_⟩
  obtain ⟨g, m, w, h0, h1, h2⟩ := BimoduleWitness.permData_leftAction_ne
  exact ⟨g, m, w, h0, h1,
    (BimoduleWitness.permData.map_activeEdge _ w).trans (congrArg₂ (· * ·) h0 h1), h2⟩

end Monoids

end InfinityCat.BimoduleCategorySanity
