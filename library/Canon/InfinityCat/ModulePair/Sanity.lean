import Canon.InfinityCat.CommutativeAlgebraObject.Sanity
import Canon.InfinityCat.CommutativeModules.Sanity
import Canon.InfinityCat.Models.TypeProductsFree
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.InfinityCat.ModuleForget
import Canon.InfinityCat.ModulePair
import Canon.InfinityCat.TensorColimits.Sanity
import Canon.Lemmas.InfinityCat.JoinFamiliesModulesFold
import Canon.Lemmas.InfinityCat.JoinFamiliesModulesTensor
import Canon.Lemmas.InfinityCat.ModuleTensorBar
import Canon.Lemmas.InfinityCat.ModuleTensorSymm
import Canon.Lemmas.InfinityCat.ModuleTensorUnit
import Canon.Lemmas.InfinityCat.ModuleTensorUnique
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.OperadicColimitUnderlying
import Canon.Lemmas.InfinityCat.RationalModuleTensor

/-!
# Tests for the tensor product of modules over a commutative algebra

The diagram of an object over `⟨2⟩` has at `⟨2⟩ ⟶ ⟨n⟩` the family over `⟨n⟩` with the two modules at
the points of the image and the algebra at the others (`exists_edge_modulePair_image`,
`exists_edge_modulePair_algebra`; in a partial order with finite joins `modulePair_join`).  On the
downward-closed subsets of `[k]` this is the family `(M, A, …, A, N)`
(`cuts_modulePair_join`); a face multiplies two neighbours and a degeneracy inserts a unit
(`cuts_map_δ`, `cuts_map_σ`).  The downward-closed subsets are cofinal among the injective maps
(`isCofinal_nerveMap_cuts`), so the bar construction has the operadic colimits of the whole diagram
(`isOperadicColimit_cuts_iff`).

A cocone on a diagram with a terminal index is an operadic colimit diagram exactly when its edge
there is coCartesian (`isOperadicColimit_iff_isCoCartesianEdge`).  If tensoring preserves colimits,
the operadic colimits of objects are their colimits (`isOperadicColimit_iff_isColimitCocone`); a
colimit that tensoring does not preserve is none (`not_isOperadicColimit_of_isEmpty`).

The tensor product is symmetric (`isModuleTensor_comm`) and invariant under equivalences of modules
(`isModuleTensor_of_isInvertibleEdge`).  The algebra is its unit (`isModuleTensor_regularModule`),
and the modules `A ⊗_A N` are exactly those equivalent to `N` as modules over `A`
(`isModuleTensor_regularModule_iff`).  Over a commutative algebra over `ℚ` the tensor products of
modules are those of Mathlib (`isModuleTensor_moduleObject_iff`).  Two copies of the monoid `ℤ/2` of
sets tensored over it have two elements and not four (`exists_isModuleTensor_card_two`).  In a
partial order with finite joins, with the joins as tensor product, the tensor product of modules is
their join (`isModuleTensor_iff`).  The object under `M ⊗_A N` is the relative tensor product of a
right and a left module (`exists_isRelativeTensorProduct`), and `M` and `N` determine it up to
equivalence (`exists_isInvertibleEdge`).
-/

namespace InfinityCat

namespace ModulePairSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)

/-- The identity of `⟨2⟩` as an injective map. -/
def identity : TwoPointed.{u} :=
  MorphismProperty.Under.mk TwoPointed.active (𝟙 (FinPtd.of.{u} 2))
    ⟨fun _ => Option.some_ne_none _, fun _ _ h => Option.some.inj h⟩

/-- The chain of an object over `⟨2⟩` is constant. -/
theorem chain_eq : X.1.1.chain = SSet.const (NFin.pt 2) :=
  yonedaEquiv.injective (((vertex_mem_fibre_iff _ _ _).1 X.2).trans (yonedaEquiv_const _).symm)

/-- At the identity of `⟨2⟩` the diagram is the object of `C` under the pair. -/
theorem modulePair_identity :
    (modulePair q A X).app (op ⦋0⦌) (nerveEquiv.symm identity) =
      (commutativeModules.forget q).app _ X.1.1 := by
  refine congrArg (X.1.1.map.app _) (Subtype.ext (Prod.ext ?_ ?_))
  · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  · refine congrArg (semiInertArrows.diagonal.app _) (?_ : NFin.pt 2 = yonedaEquiv X.1.1.chain)
    rw [chain_eq, yonedaEquiv_const]

/-- The member at `j` of the value at `⟨2⟩ ⟶ ⟨n⟩` is the value at the composite with `ρ^j`. -/
theorem exists_edge_modulePair (P : TwoPointed.{u}) (j : Fin P.right.card)
    {f : FinPtd.of.{u} 2 ⟶ FinPtd.of 1} (hf : FinPtd.IsSemiInert f)
    (h : P.hom ≫ FinPtd.rho P.right.card j = f) :
    ∃ e : Edge ((modulePair q A X).app (op ⦋0⦌) (nerveEquiv.symm P))
        (X.1.1.map.app (op ⦋0⦌) (CommutativeModulesSanity.pointAt X.1.1 (chain_eq X) f hf)),
      q.app _ e.edge = (NFin.rho P.right.card j).edge ∧ IsCoCartesianEdge q e.edge := by
  let u : TwoPointed.toSemiInert.obj P ⟶ FinPtd.SemiInertArrow.mk f hf :=
    ObjectProperty.homMk (Arrow.homMk (𝟙 _) (FinPtd.rho P.right.card j)
      ((Category.id_comp _).trans h.symm))
  let p : (matchedPairs X.1.1.chain semiInertArrows.source : SSet.{u}) _⦋1⦌ :=
    ⟨((stdSimplex.{u}.obj ⦋0⦌).σ 0 (stdSimplex.obj₀Equiv.symm 0), ComposableArrows.mk₁ u), by
      change X.1.1.chain.app _ _ = _
      rw [chain_eq X]
      exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)⟩
  have hp : semiInertArrows.target.app _ p.1.2 = (NFin.rho P.right.card j).edge :=
    nerveMap_app_mk₁ _ u
  refine ⟨Edge.mk (X.1.1.map.app _ p) ?_ ?_, ?_, ?_⟩
  · rw [← δ_naturality_apply]
    refine congrArg (X.1.1.map.app _) (Subtype.ext (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    · exact ComposableArrows.ext₀ rfl
  · rw [← δ_naturality_apply]
    refine congrArg (X.1.1.map.app _) (Subtype.ext (Prod.ext ?_ ?_))
    · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    · exact ComposableArrows.ext₀ rfl
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app X.1.1.map_proj _) p).trans hp
  · refine X.1.1.map_inert (stdSimplex.obj₀Equiv.symm 0) p rfl ?_
    exact (congrArg NFin.IsInertEdge hp).mpr (ModFam.isInert_rho _ j)

/-- The member of `⟨2⟩ ⟶ ⟨n⟩` at the image of the point `i` is the `i`-th module: it is the value of
the pair at `ρ^i`. -/
theorem exists_edge_modulePair_image (P : TwoPointed.{u}) (i : Fin 2) (j : Fin P.right.card)
    (h : P.hom i = some j) :
    ∃ e : Edge ((modulePair q A X).app (op ⦋0⦌) (nerveEquiv.symm P))
        (X.1.1.map.app (op ⦋0⦌) (CommutativeModulesSanity.pointAt X.1.1 (chain_eq X)
          (FinPtd.rho 2 i) (SemiInertSanity.isSemiInert_rho 2 i))),
      q.app _ e.edge = (NFin.rho P.right.card j).edge ∧ IsCoCartesianEdge q e.edge := by
  refine exists_edge_modulePair X P j _ (funext fun i' => ?_)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (P.prop.1 i')
  change (P.hom i').bind (FinPtd.rho.{u} P.right.card j) = FinPtd.rho.{u} 2 i i'
  rw [hb]
  change FinPtd.rho.{u} P.right.card j b = _
  by_cases hi : i' = i
  · exact (if_pos (Option.some.inj (hb.symm.trans ((congrArg P.hom hi).trans h)))).trans
      (if_pos hi).symm
  · exact (if_neg fun hj => hi (P.prop.2 (hb.trans ((congrArg some hj).trans h.symm)))).trans
      (if_neg hi).symm

/-- The other members are the algebra. -/
theorem exists_edge_modulePair_algebra (P : TwoPointed.{u}) (j : Fin P.right.card)
    (h : ∀ i, P.hom i ≠ some j) :
    ∃ e : Edge ((modulePair q A X).app (op ⦋0⦌) (nerveEquiv.symm P))
        ((algebraSection q A).app (op ⦋0⦌) (NFin.pt 1)),
      q.app _ e.edge = (NFin.rho P.right.card j).edge ∧ IsCoCartesianEdge q e.edge := by
  have hn : FinPtd.IsNull (P.hom ≫ FinPtd.rho P.right.card j) := fun i => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (P.prop.1 i)
    change (P.hom i).bind (FinPtd.rho.{u} P.right.card j) = none
    rw [hb]
    exact if_neg fun hj => h i (hb.trans (congrArg some hj))
  have hA : X.1.1.algebra = SSet.const A :=
    yonedaEquiv.injective (((vertex_mem_fibre_iff _ _ _).1 X.1.2).trans (yonedaEquiv_const _).symm)
  rw [← CommutativeModulesSanity.map_pointAt_null X.1.1 (chain_eq X) _ hn A hA]
  exact exists_edge_modulePair X P j hn.isSemiInert rfl

/-- **The faces of the bar construction.**  The `i`-th face multiplies the members `i` and
`i + 1`. -/
theorem cuts_map_δ {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 3)) :
    (TwoPointed.cuts.{u}.map (X := op (DeltaN.of fun _ => ⦋n + 1⦌))
      (Y := op (DeltaN.of fun _ => ⦋n⦌)) (Quiver.Hom.op fun _ => SimplexCategory.δ i)).right k =
        some (i.predAbove k) := by
  refine congrArg some (TwoPointed.eq_of_forall_lt_iff fun j =>
    (TwoPointed.lt_preimageCard_iff _ _ j).trans ?_)
  change (i.succAbove j : ℕ) < k ↔ _
  rw [Fin.succAbove, Fin.predAbove]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_pred, Fin.coe_castPred] <;>
    simp only [Fin.lt_def, Fin.val_castSucc] at * <;> omega

/-- **The degeneracies of the bar construction.**  The `i`-th degeneracy inserts a unit after the
member `i`. -/
theorem cuts_map_σ {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (TwoPointed.cuts.{u}.map (X := op (DeltaN.of fun _ => ⦋n⦌))
      (Y := op (DeltaN.of fun _ => ⦋n + 1⦌)) (Quiver.Hom.op fun _ => SimplexCategory.σ i)).right k =
        some (i.succ.castSucc.succAbove k) := by
  refine congrArg some (TwoPointed.eq_of_forall_lt_iff fun j =>
    (TwoPointed.lt_preimageCard_iff _ _ j).trans ?_)
  change (i.predAbove j : ℕ) < k ↔ _
  rw [Fin.succAbove, Fin.predAbove]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_pred, Fin.coe_castPred] <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- **The bar construction is cofinal.**  The functor from simplicial indices to injective maps is
cofinal. -/
theorem isCofinal_nerveMap_cuts : IsCofinal (nerveMap TwoPointed.cuts.{u}) :=
  TwoPointed.isCofinal_nerveMap_cuts

/-- **The operadic colimit over all injective maps.**  An edge from `X` to a module gives an
operadic colimit diagram on the bar construction exactly when it gives one on the whole diagram of
`X`. -/
theorem isOperadicColimit_cuts_iff [IsSymmetricMonoidal q]
    {Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌} (f : Edge X.1 Y.1)
    (hf : (commutativeModulesOver.proj q A).app _ f.edge = (NFin.fold 2).edge) :
    IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair q A X)
        (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y) ↔
      IsOperadicColimit (modulePair q A X) (modulePairCocone q A f hf)
        ((moduleForget q A).app _ Y) :=
  isOperadicColimit_cuts_modulePair_iff hf

section Join

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {a : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}

/-- **The values in a partial order with finite joins.**  For modules `m` and `n` over the algebra
`x` the value at `⟨2⟩ ⟶ ⟨k⟩` is the family with `m` and `n` at the two points of the image and `x`
at the others. -/
theorem modulePair_join
    (X : (fibre (commutativeModulesOver.proj (JoinFam.proj L) a) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    (P : TwoPointed.{u}) (j : Fin P.right.card) :
    ChainFactorization.JoinFam.memOr (ChainFactorization.JoinFam.vertexFam
        ((modulePair (JoinFam.proj L) a X).app (op ⦋0⦌) (nerveEquiv.symm P))) ⊥ j =
      if P.hom (0 : Fin 2) = some j then ModFam.objectValue X 0
      else if P.hom (1 : Fin 2) = some j then ModFam.objectValue X 1
      else ModFam.algebraValue a := by
  refine (congrArg (fun Z => ChainFactorization.JoinFam.memOr Z ⊥ (j : ℕ))
    (ModFam.vertexFam_modulePair X P)).trans ((dif_pos j.2).trans ?_)
  have upper : ∀ l, ModFam.algebraValue a ≤ l →
      (∀ i : Fin 2, P.hom i = some j → ModFam.objectValue X i ≤ l) →
      ModFam.value (ModFam.pairVertex X.1.1) (Arrow.mk P.hom) j ≤ l := fun l hb h =>
    ModFam.value_le _ (Arrow.mk P.hom) j (le_of_eq_of_le (ModFam.base_pairVertex_over X.1) hb) h
  have lower := fun i => ModFam.objectValue_le_value (X := X) P i j
  have image : ∀ i : Fin 2, P.hom i = some j →
      ModFam.value (ModFam.pairVertex X.1.1) (Arrow.mk P.hom) j = ModFam.objectValue X i :=
    fun i hi => le_antisymm (upper _ (ModFam.le_objectValue X i) fun i' hi' =>
      le_of_eq (congrArg (ModFam.objectValue X ·.val) (P.prop.2 (hi'.trans hi.symm)))) (lower i hi)
  split_ifs with h₀ h₁
  · exact image 0 h₀
  · exact image 1 h₁
  · exact le_antisymm (upper _ le_rfl (Fin.forall_fin_two.2 ⟨fun h => absurd h h₀,
      fun h => absurd h h₁⟩)) (le_of_eq_of_le (ModFam.base_pairVertex_over X.1).symm le_sup_left)

/-- **The bar construction.**  For modules `m` and `n` over the algebra `x` in a partial order with
finite joins the bar construction has at `[k]` the family `m, x, …, x, n` with `k` copies of `x`. -/
theorem cuts_modulePair_join
    (X : (fibre (commutativeModulesOver.proj (JoinFam.proj L) a) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    (k : ℕ) (j : Fin (k + 2)) :
    ChainFactorization.JoinFam.memOr (ChainFactorization.JoinFam.vertexFam
        ((nerveMap TwoPointed.cuts ≫ modulePair (JoinFam.proj L) a X).app (op ⦋0⦌)
          (nerveEquiv.symm (op (DeltaN.of fun _ => ⦋k⦌))))) ⊥ j =
      if j = 0 then ModFam.objectValue X 0
      else if j = Fin.last _ then ModFam.objectValue X 1
      else ModFam.algebraValue a := by
  refine (congrArg (fun Z => ChainFactorization.JoinFam.memOr (ChainFactorization.JoinFam.vertexFam
    ((modulePair (JoinFam.proj L) a X).app (op ⦋0⦌) Z)) ⊥ (j : ℕ))
      (nerveMap_app_mk₀ TwoPointed.cuts _)).trans
        ((modulePair_join X (TwoPointed.cuts.obj (op (DeltaN.of fun _ => ⦋k⦌))) j).trans ?_)
  exact ite_congr (propext ((Option.some.injEq _ _).to_iff.trans eq_comm)) (fun _ => rfl) fun _ =>
    ite_congr (propext ((Option.some.injEq _ _).to_iff.trans eq_comm)) (fun _ => rfl) fun _ => rfl

/-- **The tensor product in a partial order with finite joins.**  A module is `M ⊗_A N` exactly
when its element is the join of those of `M` and `N`. -/
theorem isModuleTensor_iff
    (M N Y : (underlying (commutativeModulesOver.proj (JoinFam.proj L) a) : SSet.{u}) _⦋0⦌) :
    IsModuleTensor (JoinFam.proj L) a M N Y ↔
      ModFam.moduleValue Y = ModFam.moduleValue M ⊔ ModFam.moduleValue N := by
  constructor
  · rintro ⟨-, X, e₀, e₁, f, hf, h₀, c₀, h₁, c₁, h⟩
    rw [ModFam.moduleValue_eq_objectValue X 0 e₀ h₀ c₀,
      ModFam.moduleValue_eq_objectValue X 1 e₁ h₁ c₁]
    exact (ModFam.isOperadicColimit_iff f hf).1 h
  · intro hY
    obtain ⟨X, hX₀, hX₁⟩ := ModFam.exists_objectValue_eq _ _ (ModFam.le_moduleValue M)
      (ModFam.le_moduleValue N)
    have key : ∀ (i : Fin 2) (K : (underlying (commutativeModulesOver.proj (JoinFam.proj L) a) :
        SSet.{u}) _⦋0⦌), ModFam.objectValue X i = ModFam.moduleValue K →
        ∃ e : Edge X.1 K.1,
          (commutativeModulesOver.proj (JoinFam.proj L) a).app _ e.edge = (NFin.rho 2 i).edge ∧
            IsCoCartesianEdge (commutativeModulesOver.proj (JoinFam.proj L) a) e.edge := by
      intro i K hK
      obtain rfl : K = ModFam.moduleAt a (ModFam.objectValue X i) (ModFam.le_objectValue X i) :=
        ModFam.moduleValue_injective (hK.symm.trans (ModFam.moduleValue_moduleAt _ _).symm)
      exact ⟨ModFam.memberEdge X i, ModFam.proj_memberEdge X i,
        ModFam.isCoCartesianEdge_memberEdge X i⟩
    obtain ⟨e₀, h₀, c₀⟩ := key 0 M hX₀
    obtain ⟨e₁, h₁, c₁⟩ := key 1 N hX₁
    obtain rfl : Y = ModFam.moduleAt a (ModFam.objectValue X 0 ⊔ ModFam.objectValue X 1)
        ((ModFam.le_objectValue X 0).trans le_sup_left) :=
      ModFam.moduleValue_injective (by rw [ModFam.moduleValue_moduleAt, hY, hX₀, hX₁])
    exact ⟨JoinFam.isSymmetricMonoidal_proj L, X, e₀, e₁, _,
      ModFam.proj_foldEdge X _ le_sup_left le_sup_right, h₀, c₀, h₁, c₁,
      (ModFam.isOperadicColimit_iff _ _).2 (ModFam.moduleValue_moduleAt _ _)⟩

end Join

/-- **Operadic colimits of one object.**  An edge to an object over `⟨1⟩` is an operadic colimit
diagram exactly when it is coCartesian, and so is a cocone on a diagram with a terminal index when
its edge at this index is. -/
theorem isOperadicColimit_iff_isCoCartesianEdge [IsSymmetricMonoidal q] {J : Type u}
    [Category.{0} J] {t : J} (ht : IsTerminal t) (F : nerve J ⊗ Δ[1] ⟶ C)
    {y : (underlying q : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ F = SSet.const y.1) :
    IsOperadicColimit (ι₀ ≫ F) F y ↔ IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm t)) (𝟙 _) ≫ F)) :=
  isOperadicColimit_iff_of_isTerminal ht F hy

/-- **Operadic colimits in the underlying infinity-category.**  If the tensor product preserves
colimits of the shape `K` in each variable, a cocone of objects over `⟨1⟩` on a diagram of this
shape is an operadic colimit diagram exactly when it is a colimit cocone. -/
theorem isOperadicColimit_iff_isColimitCocone [IsSymmetricMonoidal q] {K : SSet.{u}}
    (h : IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q)
    (c : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})) (y : (underlying q : SSet.{u}) _⦋0⦌) :
    IsOperadicColimit (ι₀ ≫ c ≫ (underlying q).ι) (c ≫ (underlying q).ι) y ↔
      IsColimitCocone c y :=
  (isOperadicColimit_comp_ι_iff c y).trans ⟨And.left, fun hc => ⟨hc, fun _ T hT =>
    ((TensorColimitsSanity.isCompatibleWithColimitsOfShape_commutative_iff K q).1 h).2 2 1 _ T hT
      c y hc⟩⟩

/-- **Tensoring has to preserve the colimit.**  In truth values with the disjunction as tensor
product the empty diagram has a colimit, the false one, but no operadic colimit: its disjunction
with the true one is not the false one. -/
theorem not_isOperadicColimit_of_isEmpty {K : SSet.{u}} [IsEmpty (K _⦋0⦌)] :
    (∃ h y, IsColimitCocone (h : K ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u} : SSet.{u})) y) ∧
      ∀ p F y, ¬IsOperadicColimit (q := PropFam.proj.{u}) (p : K ⟶ _) F y := by
  obtain ⟨V, hV⟩ := TensorColimitsSanity.exists_val_iff.{u} True
  obtain ⟨x, hx⟩ := TensorColimitsSanity.exists_val_iff.{u} False
  refine ⟨⟨SSet.const x, x, (PropFam.isColimitCocone_iff _ x).2 ⟨rfl, fun h => (hx.1 h).elim⟩⟩, ?_⟩
  rintro p F y ⟨-, σ, h, -, -, -, -, hT⟩
  obtain ⟨k, -⟩ := ((PropFam.isColimitCocone_iff _ _).1 (hT V (SSet.const V)
    ((TensorColimitsSanity.isTensorFunctor_proj_iff 2 1 (fun _ => V) (SSet.const V)).2 fun c =>
      ⟨fun _ => Or.inr ⟨⟨0, by decide⟩, hV.2 trivial⟩,
        fun _ => (congrArg PropFam.val (SSet.const_app_vertex V c)).mpr (hV.2 trivial)⟩))).2
          ((congrArg PropFam.val (SSet.const_app_vertex V y)).mpr (hV.2 trivial))
  exact isEmptyElim k

/-- **Tensoring preserves the tensor product of modules**: it is an operadic colimit of the bar
construction, and in truth values the colimit of the empty diagram, which the disjunction with the
true one does not preserve, is none. -/
theorem isOperadicColimit_of_isModuleTensor {K : SSet.{u}} [IsEmpty (K _⦋0⦌)] :
    ((∃ h y, IsColimitCocone (h : K ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u} : SSet.{u})) y) ∧
        ∀ p F y, ¬IsOperadicColimit (q := PropFam.proj.{u}) (p : K ⟶ _) F y) ∧
      ∀ {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A} {M N Y}, IsModuleTensor q A M N Y →
        ∃ X F, IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair q A X) F
          ((moduleForget q A).app _ Y) :=
  ⟨not_isOperadicColimit_of_isEmpty, fun ⟨_, X, _, _, _, _, _, _, _, _, h⟩ => ⟨X, _, h⟩⟩

/-- **The tensor product is symmetric.**  A module is `M ⊗_A N` exactly when it is `N ⊗_A M`. -/
theorem isModuleTensor_comm
    (M N Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) :
    IsModuleTensor q A M N Y ↔ IsModuleTensor q A N M Y :=
  ⟨IsModuleTensor.symm, IsModuleTensor.symm⟩

/-- **The algebra is the unit.**  In a symmetric monoidal infinity-category every module `N` over a
commutative algebra `A` is `A ⊗_A N`. -/
theorem isModuleTensor_regularModule [IsSymmetricMonoidal q]
    (N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) :
    IsModuleTensor q A (regularModule q A) N N :=
  isModuleTensor_regularModule_left N

/-- **The module structure of the tensor product.**  A module is `A ⊗_A N` exactly when it is
equivalent to `N` as a module over `A`. -/
theorem isModuleTensor_regularModule_iff [IsSymmetricMonoidal q]
    (N Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) :
    IsModuleTensor q A (regularModule q A) N Y ↔ ∃ v : Edge N Y, IsInvertibleEdge v :=
  InfinityCat.isModuleTensor_regularModule_iff

/-- A module equivalent to `M ⊗_A N` is `M ⊗_A N`. -/
theorem isModuleTensor_of_isInvertibleEdge
    {M N Y Y' : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    (h : IsModuleTensor q A M N Y) {v : Edge Y Y'} (hv : IsInvertibleEdge v) :
    IsModuleTensor q A M N Y' :=
  h.of_isInvertibleEdge hv

/-- **The relative tensor product of a right and a left module.**  The object under `M ⊗_A N` is the
relative tensor product, in the monoidal infinity-category underlying `C`, of the pair of bimodules
of an object over `⟨2⟩` with the members `M` and `N`. -/
theorem exists_isRelativeTensorProduct
    {M N Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    (h : IsModuleTensor q A M N Y) :
    ∃ (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
      (e₀ : Edge X.1 M.1) (e₁ : Edge X.1 N.1)
      (z : (deltaUnderlying 1 (pullback.fst (NDelta.cut.{u} 1) q) : SSet.{u}) _⦋0⦌),
      (commutativeModulesOver.proj q A).app _ e₀.edge = (NFin.rho 2 0).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₀.edge ∧
        (commutativeModulesOver.proj q A).app _ e₁.edge = (NFin.rho 2 1).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₁.edge ∧
        IsRelativeTensorProduct (pullback.fst (NDelta.cut.{u} 1) q) (bimodulePair q A X) z ∧
        (pullback.snd (NDelta.cut.{u} 1) q).app _ z.1 = ((moduleForget q A).app _ Y).1 := by
  obtain ⟨hq, X, e₀, e₁, f, hf, h₀, c₀, h₁, c₁, h⟩ := h
  obtain ⟨z, hz, hz'⟩ := exists_isRelativeTensorProduct_of_isOperadicColimit f hf h
  exact ⟨X, e₀, e₁, z, h₀, c₀, h₁, c₁, hz, hz'⟩

/-- The module `M` is the member at `i` of the object `X` over `⟨2⟩`. -/
def IsMember (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌) (i : Fin 2)
    (M : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ e : Edge X.1 M.1, (commutativeModulesOver.proj q A).app _ e.edge = (NFin.rho 2 i).edge ∧
    IsCoCartesianEdge (commutativeModulesOver.proj q A) e.edge

/-- In short: `M ⊗_A N` is a relative tensor product of the pair of `M` and `N`. -/
theorem exists_isMember_isRelativeTensorProduct
    {M N Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    (h : IsModuleTensor q A M N Y) :
    ∃ (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
      (z : (deltaUnderlying 1 (pullback.fst (NDelta.cut.{u} 1) q) : SSet.{u}) _⦋0⦌),
      IsMember X 0 M ∧ IsMember X 1 N ∧
        IsRelativeTensorProduct (pullback.fst (NDelta.cut.{u} 1) q) (bimodulePair q A X) z ∧
        (pullback.snd (NDelta.cut.{u} 1) q).app _ z.1 = ((moduleForget q A).app _ Y).1 :=
  let ⟨X, e₀, e₁, z, h₀, c₀, h₁, c₁, h⟩ := exists_isRelativeTensorProduct h
  ⟨X, z, ⟨e₀, h₀, c₀⟩, ⟨e₁, h₁, c₁⟩, h⟩

/-- **The tensor product is unique.**  Two modules that are both `M ⊗_A N` have equivalent
underlying objects. -/
theorem exists_isInvertibleEdge
    {M N Y Y' : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    (h : IsModuleTensor q A M N Y) (h' : IsModuleTensor q A M N Y') :
    ∃ e : Edge ((moduleForget q A).app _ Y) ((moduleForget q A).app _ Y'), IsInvertibleEdge e :=
  h.exists_isInvertibleEdge h'

/-- The commutative algebra of sets of a commutative monoid. -/
theorem exists_algebra_typeProd (G : Type) [AddCommMonoid G] :
    ∃ a : (operadAlgebras (𝟙 NFin.{1}) TypeProd.proj : SSet.{1}) _⦋0⦌,
      algebraSection TypeProd.proj a =
        nerveMap (TypeFam.constSection PUnit ⋙ TypeProd.free G) := by
  obtain ⟨h₁, h₂⟩ := SymmetricMonoidalInfinityCategory.isCommutativeAlgebraObject_free G
  let E : NFin.{1} ⟶ nerve TypeProd := nerveMap (TypeFam.constSection PUnit ⋙ TypeProd.free G)
  refine ⟨⟨homVertexEquiv NFin.{1} (nerve TypeProd) E, ?_, fun v => ?_⟩,
    Equiv.symm_apply_apply (homVertexEquiv NFin.{1} (nerve TypeProd)) E⟩
  · exact (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) h₁)
  · obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
    refine (congrArg (IsOperadMap (𝟙 NFin.{1}) TypeProd.proj)
      (Equiv.symm_apply_apply (homVertexEquiv NFin.{1} (nerve TypeProd)) E)).mpr
      ⟨h₁, fun e he => ⟨?_, h₂ e he.1⟩⟩
    exact (congrArg NFin.IsInertEdge
      (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋1⦌)) e)).mpr he.1

/-- **Two copies of `ℤ/2` tensored over `ℤ/2` are one copy.**  In sets with the cartesian
product the commutative monoid `ℤ/2` is an algebra with two elements.  Two copies of its regular
module have a tensor product over it, and every one has two elements and not the four of the product
in sets. -/
theorem exists_isModuleTensor_card_two :
    ∃ a : (operadAlgebras (𝟙 NFin.{1}) TypeProd.proj : SSet.{1}) _⦋0⦌,
      IsModuleTensor TypeProd.proj a (regularModule _ a) (regularModule _ a)
        (regularModule _ a) ∧
      ∀ Y, IsModuleTensor TypeProd.proj a (regularModule _ a) (regularModule _ a) Y →
        Nat.card (nerveEquiv (TypeProd.underlyingIso.inv.app _ ((moduleForget _ a).app _ Y))) =
          2 := by
  obtain ⟨a, ha⟩ := exists_algebra_typeProd (ZMod 2)
  refine ⟨a, isModuleTensor_regularModule _, fun Y hY => ?_⟩
  obtain ⟨e, he⟩ := (isModuleTensor_regularModule (regularModule _ a)).exists_isInvertibleEdge hY
  have := (isInvertibleEdge_iff_isIso_homEquiv _).1 (he.map TypeProd.underlyingIso.inv)
  refine (Nat.card_congr (asIso (nerve.homEquiv
    (e.map TypeProd.underlyingIso.inv))).toEquiv).symm.trans ?_
  rw [TypeProd.underlyingIso_inv_app_eq (d := op ⦋0⦌) _
    (ComposableArrows.mk₀ (PUnit.{1} →₀ ZMod 2))]
  · exact (Nat.card_congr Finsupp.equivFunOnFinite).trans
      ((Nat.card_congr (Equiv.funUnique _ _)).trans (Nat.card_zmod 2))
  · refine (CommutativeModulesSanity.forget_regularModule _).trans ?_
    rw [ha]
    exact ComposableArrows.ext₀ rfl

section Rational

open FurtherTheory.RationalAlgebra FoundationalLemmas.TensorPresentable

/-- **Modules over a commutative ring.**  Let `M`, `N` and `P` be modules over a commutative algebra
`R` over `ℚ`.  In the rational vector spaces with the tensor product the module `P` is the tensor
product of `M` and `N` over `R` exactly when it is the one of Mathlib: some bilinear map
`M × N ⟶ P` makes it isomorphic to `M ⊗[R] N`. -/
theorem isModuleTensor_moduleObject_iff (R M N P : Type) [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module ℚ M] [Module R M] [IsScalarTower ℚ R M] [AddCommGroup N] [Module ℚ N]
    [Module R N] [IsScalarTower ℚ R N] [AddCommGroup P] [Module ℚ P] [Module R P]
    [IsScalarTower ℚ R P] :
    IsModuleTensor RatVect.proj (algebra R) (moduleObject R M) (moduleObject R N)
        (moduleObject R P) ↔ ∃ β : M →ₗ[R] N →ₗ[R] P, IsTensorProduct β :=
  FurtherTheory.RationalAlgebra.isModuleTensor_moduleObject_iff R M N P

end Rational

end ModulePairSanity

end InfinityCat
