/-
Maps between algebras with fixed ends are determined by their values.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Discrete
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.SymmetricMonoidal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Cells

/-!
# Maps between composite algebras are determined by their values

Let `Y` be the `Γ`-object of composite algebras in the rows of a bicategory.  A chain of
transformations between maps of algebras consists of values at all pointed finite sets under `⟨k⟩`.
For `k = 1` the value at the identity of `⟨1⟩` determines the others, because coCartesian 1-cells
lead to them, composition with which is faithful on 2-cells.

* `ComparisonTheorems.TCPresentation.eq_of_levelValue_eq`: families of simplices of `Y` with the same ends
  and the same values at the places are equal if they have the same value at the identity of `⟨1⟩`.
-/

universe u v w w'

open CategoryTheory Simplicial MonoidalCategory Opposite Bicategory
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat Published2.DuskinNerve
open SSet (ι₀ ι₁)

namespace ComparisonTheorems.TCPresentation

open StrongArrows

section

variable {U O D L P N : SSet.{u}}

/-- The inclusion of the first variable at vertices of the others. -/
noncomputable abbrev atVertices (o : O _⦋0⦌) (v : D _⦋0⦌) (t : L _⦋0⦌) :
    U ⟶ ((U ⊗ O) ⊗ D) ⊗ L :=
  lift (lift (lift (𝟙 U) (SSet.const o)) (SSet.const v)) (SSet.const t)

/-- The restriction of the map of four variables to the first variable. -/
theorem atVertices_comp_familyHom (x : L ⟶ (ihom D).obj ((ihom O).obj ((ihom U).obj P ⊗ N)))
    (o : O _⦋0⦌) (v : D _⦋0⦌) (t : L _⦋0⦌) :
    atVertices o v t ≫ familyHom x = (homVertexEquiv U P).symm (((homVertexEquiv O _).symm
      (((homVertexEquiv D _).symm (x.app _ t)).app _ v) ≫ fst _ _).app _ o) := by
  have h : (homVertexEquiv O _).symm (((homVertexEquiv D _).symm (x.app _ t)).app _ v) =
      lift (lift (𝟙 O) (SSet.const v)) (SSet.const t) ≫ totalMap x := by
    rw [homVertexEquiv_symm_app_eq x, homVertexEquiv_symm_app_eq,
      MonoidalClosed.uncurry_natural_left, totalMap, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  rw [h, Category.assoc, homVertexEquiv_symm_app_eq, MonoidalClosed.uncurry_natural_left,
    familyHom]
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end

section

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {k : SegalGamma} {K : Fin (n + 1 + m) → SimplexCategory} {L : SSet.{u}}

/-- A family of chains of composite algebras has coCartesian edges of the row at `(0, …, 0)` as its
values on edges of pointed finite sets. -/
theorem exists_atVertices_comp_levelHom (hι : IsAlgRowsEmbedding π ι)
    (z : L ⟶ (Y.obj k).obj (op K))
    (o : (NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) _⦋0⦌)
    (v : (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))) _⦋0⦌) (t : L _⦋0⦌) :
    ∃ f : gammaUnder.{u}.obj (op k) ⟶ 𝒱.obj (op (zeroIndex m)),
      (∀ e, IsCoCartesianEdge (π.app (op (zeroIndex m))) (f.app _ e)) ∧
        atVertices o v t ≫ levelHom (z ≫ (ι.app k).app (op K)) = f ≫ 𝒱.map (toZero _).op := by
  obtain ⟨G, hG⟩ := (exists_cell_iff hι _).1 ⟨z.app _ t, rfl⟩
  obtain ⟨c, -, hc⟩ := exists_degenerate_eq (G.app _ v)
  have h := atVertices_comp_familyHom (N := NDelta.{u} n) (z ≫ (ι.app k).app (op K)) o v t
  refine ⟨(homVertexEquiv _ _).symm (c.app _ o).1.1,
    (vertex_mem_fullSubcomplex_iff _).1 (c.app _ o).2.2, h.trans ?_⟩
  have h' : (homVertexEquiv _ _).symm (((homVertexEquiv _ _).symm
      ((z ≫ (ι.app k).app (op K)).app _ t)).app _ v) = degenerate _ c := by
    refine Eq.trans ?_ hc.symm
    exact congrArg (fun φ => (homVertexEquiv _ _).symm (φ.app _ v)) hG.symm
  have h'' := congrArg (fun φ => (homVertexEquiv _ _).symm
    (NatTrans.app (C := SimplexCategoryᵒᵖ) (D := Type u) (φ ≫ fst _ _) _ o)) h'
  exact h''.trans (homVertexEquiv_symm_map_app (𝒱.map (toZero _).op) (c.app _ o).1.1)

end

section

variable {B : Type v} [Bicategory.{w, w'} B]

open SSet.stdSimplex (obj₀Equiv)

/-- A chain whose edge comes from the row of chains of length zero is constant. -/
theorem exists_const_of_cellEdge_eq {l : (Fin 1 → SimplexCategory)ᵒᵖ}
    {f : op (zeroIndex 1) ⟶ l} {x y : B} {F : Fin ((l.unop 0).len + 1) ⥤ (x ⟶ y)}
    {s : ((rows B).obj (op (zeroIndex 1))) _⦋1⦌}
    (h : cellEdge (B := Chains B (l.unop 0)) (x := x) (y := y) F = ((rows B).map f).app _ s) :
    ∃ a : x ⟶ y, F = (Functor.const _).obj a ∧ cellEdge (Chains.const ⦋0⦌ a) = s := by
  have hc {x y : Chains B ⦋0⦌} (F : x ⟶ y) : Chains.const ⦋0⦌ (F.obj 0) = F :=
    eq_of_heq (Chains.heq_of_obj_zero rfl rfl .rfl)
  obtain ⟨x', y', a, rfl⟩ : ∃ (x' y' : B) (a : x' ⟶ y'), cellEdge (Chains.const ⦋0⦌ a) = s :=
    ⟨_, _, _, (congrArg cellEdge (hc _)).trans (cellEdge_map (B := Chains B ⦋0⦌) s)⟩
  have hF : cellEdge (B := Chains B (l.unop 0)) (x := x) (y := y) F =
      cellEdge (Chains.const (l.unop 0) a) := by
    refine h.trans (ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega)
    · fin_cases i <;> rfl
    · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
      rfl
  obtain ⟨rfl, rfl, h⟩ := heq_of_cellEdge_eq hF
  exact ⟨a, eq_of_heq h, rfl⟩

end

section

universe z

variable {k : Type z} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{z + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{z} k)) 1} {m : SegalGamma}
  {K : Fin (1 + 1 + 1) → SimplexCategory} {L : SSet.{z + 2}}

/-- A family of chains of composite algebras in finitely cocomplete linear categories has a constant
chain on every edge of pointed finite sets, and composition with it is faithful. -/
theorem exists_map_eq_const (hι : IsAlgRowsEmbedding (rexProj k) ι) (z : L ⟶ (Y.obj m).obj (op K))
    {H : Diagram (levelDomain 1 1 m K ⊗ L) (Chains (RexOp k) (K 2))}
    (hH : Diagram.homEquiv H = levelHom (z ≫ (ι.app m).app (op K)))
    {u u' : (gammaUnder.{z + 2}.obj (op m)) _⦋0⦌} (e : SSet.Edge u u')
    (o : (NDelta.over.{z + 2} ((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K))) _⦋0⦌)
    (v : (SSet.stdSimplex.{z + 2}.obj ((takeFunctor (1 + 1) 1).obj K (Fin.last 1))) _⦋0⦌)
    (t : L _⦋0⦌) : ∃ a, H.map (prodEdge (prodEdge (prodEdge e (.id o)) (.id v)) (.id t)) =
      (Functor.const _).obj a ∧ ∀ {y : RexOp k} (p q : _ ⟶ y),
        Function.Injective fun η : p ⟶ q => a ◁ η := by
  obtain ⟨f, hf, hf'⟩ := exists_atVertices_comp_levelHom hι z o v t
  let E := prodEdge (prodEdge (prodEdge e (.id o)) (.id v)) (.id t)
  let l := (dropFunctor (1 + 1) 1).obj K
  have h : cellEdge (H.map E) =
      ((rows (RexOp k)).map (toZero l).op).app _ (f.app _ e.edge) := by
    refine (toHom_app_edge H E).symm.trans ?_
    refine (congrArg (fun φ => φ.app _ E.edge) hH).trans ?_
    have hσ {X : SSet.{z + 2}} (x : X _⦋0⦌) : (SSet.Edge.id x).edge =
        (SSet.const x : gammaUnder.obj (op m) ⟶ X).app _ e.edge :=
      congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op x) (Subsingleton.elim _ _)
    refine Eq.trans ?_ (congrArg (fun φ => φ.app _ e.edge) hf')
    exact congrArg _ (Prod.ext (Prod.ext (Prod.ext rfl (hσ o)) (hσ v)) (hσ t))
  obtain ⟨a, ha, ha'⟩ := exists_const_of_cellEdge_eq (l := op l) h
  refine ⟨a, ha, fun p q => ?_⟩
  exact whiskerLeft_injective_of_row (P := RexOp.proj k) RexOp.exists_isUniversalCell
    (l := op (zeroIndex 1)) (F := (Functor.const _).obj a) (ha'.symm ▸ hf _) 0

/-- Every pointed map is the end of an edge that starts at the identity. -/
theorem exists_edge_gammaIdentity {m : SegalGamma} (u : (gammaUnder.{u}.obj (op m)) _⦋0⦌) :
    Nonempty (SSet.Edge (Bridge.gammaIdentity m) u) := by
  obtain ⟨u, rfl⟩ := nerveEquiv.symm.surjective u
  exact ⟨nerve.edgeMk (Under.homMk u.hom)⟩

/-- Families of chains of transformations between maps of composite algebras with the same ends and
the same values at all places are equal if they have the same value at the identity of `⟨1⟩`. -/
theorem eq_of_levelValue_eq (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hK : K 1 = ⦋1⦌) {z z' : L ⟶ (Y.obj (1 : ℕ)).obj (op K)}
    (h : ∀ {K'} (f : K' ⟶ K), K' 2 = ⦋0⦌ →
      z ≫ (Y.obj (1 : ℕ)).map f.op = z' ≫ (Y.obj (1 : ℕ)).map f.op)
    (h' : ∀ {K'} (f : K' ⟶ K), K' 1 = ⦋0⦌ →
      z ≫ (Y.obj (1 : ℕ)).map f.op = z' ≫ (Y.obj (1 : ℕ)).map f.op)
    (hv : levelValue (z ≫ (ι.app (1 : ℕ)).app (op K)) =
      levelValue (z' ≫ (ι.app (1 : ℕ)).app (op K))) : z = z' := by
  obtain ⟨a, c, rfl⟩ : ∃ a c, K = ![a, ⦋1⦌, c] :=
    ⟨K 0, K 2, funext fun i => by fin_cases i <;> first | rfl | exact hK⟩
  have := (hι (1 : ℕ) ![a, ⦋1⦌, c]).1
  refine (cancel_mono ((ι.app (1 : ℕ)).app (op ![a, ⦋1⦌, c]))).1 ?_
  obtain ⟨H, hH⟩ := Diagram.homEquiv.surjective (levelHom (z ≫ (ι.app (1 : ℕ)).app _))
  obtain ⟨H', hH'⟩ := Diagram.homEquiv.surjective (levelHom (z' ≫ (ι.app (1 : ℕ)).app _))
  refine levelHom_ext (hH.symm.trans ((congrArg Diagram.homEquiv ?_).trans hH'))
    (levelBase_eq_of_atPlace (comp_map_eq_of_comp_map_eq (h (atPlace a _ c 0) rfl)))
  have hp (i : Fin (c.len + 1)) :=
    eval_eq_of_atPlace hH hH' (comp_map_eq_of_comp_map_eq (h (atPlace a _ c i) rfl))
  have he (i : Fin 2) :=
    comap_eq_of_atMapEnd hH hH' (comp_map_eq_of_comp_map_eq (h' (atMapEnd a c i) rfl))
  refine Chains.ext_of_injective hp (he 0) (he 1) fun ⟨u, o⟩ t => ?_
  obtain ⟨e⟩ := exists_edge_gammaIdentity u
  obtain ⟨α, hα, hα'⟩ := exists_map_eq_const hι z' hH' e o (SSet.stdSimplex.obj₀Equiv.symm 0) t
  refine ⟨(Bridge.gammaIdentity _, o), prodEdge e (.id o), α, hα, hα', ?_⟩
  have hc : H.comap (atIdentity 1 1 _ ▷ L) = H'.comap (atIdentity 1 1 _ ▷ L) :=
    comap_eq_of_comp_eq ((congrArg (_ ≫ ·) hH).trans ((levelValue_eq _).symm.trans
      (hv.trans ((levelValue_eq _).trans (congrArg (_ ≫ ·) hH'.symm)))))
  let E := prodEdge (prodEdge (.id o) edge₁) (.id t)
  have hE : (prodEdge (prodEdge (.id (Bridge.gammaIdentity (1 : ℕ), o)) edge₁) (.id t)).edge =
      (E.map (atIdentity 1 1 ![a, ⦋1⦌, c] ▷ L)).edge :=
    Prod.ext (Prod.ext (Prod.ext (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (gammaUnder.obj _).map φ.op _)
      (Subsingleton.elim _ _)) rfl) rfl) rfl
  exact (H.map_heq hE).trans ((congr_arg_heq (fun Z => Diagram.map Z E) hc).trans
    (H'.map_heq hE).symm)

end

end ComparisonTheorems.TCPresentation
