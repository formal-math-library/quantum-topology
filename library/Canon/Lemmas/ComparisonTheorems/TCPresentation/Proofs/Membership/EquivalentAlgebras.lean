/-
Points whose first algebras are equivalent to a given algebra in the 2-category of finitely
cocomplete categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.ChainRows.Invertible
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.FixedEnds
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Transformations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.FirstAlgebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.StringsBase
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.SymmetricMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.NerveExt

/-!
# Points with equivalent algebras

Two algebras in the 2-category of finitely cocomplete categories are diagrams of families, and a
transformation between these with an inverse up to isomorphism is an equivalence of algebras.  The
points of a `Γ`-object of composite algebras whose first algebra is equivalent to a given one form a
component.

## Main results

* `ComparisonTheorems.TCPresentation.isEquivalentToAlgebra_iff`
* `ComparisonTheorems.TCPresentation.isEquivalentToAlgebra_strings_iff`
-/

universe u v w w'

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits Bicategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

section Nerve

variable {B : Type v} [Bicategory.{w, w'} B]

/-- The edge of a 1-cell with an inverse up to isomorphism is an equivalence. -/
theorem isEquivalenceEdge_cellEdge {x y : B} {f : x ⟶ y} {g : y ⟶ x} (η : f ≫ g ≅ 𝟙 x)
    (ε : g ≫ f ≅ 𝟙 y) : IsEquivalenceEdge_o (Edge.mk' (X := duskinNerve B) (cellEdge f)) := by
  obtain ⟨h₂, h₀, h₁⟩ := δ_cellTriangle η
  obtain ⟨h₂', h₀', h₁'⟩ := δ_cellTriangle ε
  exact isEquivalenceEdge_of_edge_eq
    (e := .mk (cellEdge f) (δ_one_cellEdge f) (δ_zero_cellEdge f)) rfl
    ⟨⟨.mk (cellEdge g) (δ_one_cellEdge g) (δ_zero_cellEdge g),
      .mk (cellTriangle η) h₂ h₀ (h₁.trans (σ_cellVertex x).symm),
      .mk (cellTriangle ε) h₂' h₀' (h₁'.trans (σ_cellVertex y).symm)⟩⟩

/-- The rows of chains of length zero are the Duskin nerve. -/
theorem isIso_firstNerve {l : SimplexCategory} (hl : l = ⦋0⦌) : IsIso (firstNerve B l) := by
  subst hl
  have : ∀ n, IsIso ((firstNerve B ⦋0⦌).app n) := fun n =>
    (isIso_iff_bijective _).2 Chains.eval_bijective
  exact NatIso.isIso_of_isIso_app _

/-- Equal 1-cells have the same edge. -/
theorem cellEdge_eq_of_heq {x y x' y' : B} {f : x ⟶ y} {f' : x' ⟶ y'} (hx : x = x') (hy : y = y')
    (h : f ≍ f') : cellEdge f = cellEdge f' := by
  subst hx hy h
  rfl

/-- A transformation of diagrams is a homotopy between their maps to the Duskin nerve. -/
theorem exists_homotopy_toHom {K : SSet.{max v w w'}} {X X' : Diagrams K B} (σ : X ⟶ X') :
    ∃ H : K ⊗ Δ[1] ⟶ duskinNerve B, ι₀ ≫ H = X.as.toHom ∧ ι₁ ≫ H = X'.as.toHom ∧
      ∀ x : K _⦋0⦌, H.app _ (K.σ 0 x, stdSimplex.objMk₁ 1) = cellEdge (σ.app x) := by
  obtain ⟨G, -⟩ := Choices.exists_eq_of_unique (W := arrowDiagram σ)
    (fun _ _ _ _ _ => False) (fun _ _ _ _ _ _ h => h.elim) fun _ _ _ _ _ _ h => h.elim
  have h₀ : G.uncurry.comap ι₀ = X.as := by
    rw [comap_ι₀_eq, G.curry_uncurry]
    rfl
  have h₁ : G.uncurry.comap ι₁ = X'.as := by
    rw [comap_ι₁_eq, G.curry_uncurry]
    rfl
  refine ⟨G.uncurry.toHom, ?_, ?_, fun x => ?_⟩
  · rw [← toHom_comap, h₀]
  · rw [← toHom_comap, h₁]
  · have hE : (prodEdge (.id x) edge₁).edge = (K.σ 0 x, stdSimplex.objMk₁ 1) :=
      Prod.ext rfl (by ext i; fin_cases i <;> rfl)
    exact (congrArg (G.uncurry.toHom.app _) hE.symm).trans
      ((toHom_app_edge G.uncurry (prodEdge (.id x) edge₁)).trans (cellEdge_eq_of_heq rfl rfl
        (congr_arg_heq (fun W : Diagram Δ[1] (Diagrams K B) => (W.map edge₁).app x)
          G.curry_uncurry)))

end Nerve

end ComparisonTheorems.TCPresentation

namespace ComparisonTheorems.TCPresentation

/-- Maps of pointed finite sets of the same sizes with the same values are equal as arrows. -/
theorem mk₁_finPtd_eq {a b a' b' : ℕ} {f : FinPtd.of.{u} a ⟶ FinPtd.of b}
    {g : FinPtd.of.{u} a' ⟶ FinPtd.of b'} (ha : a = a') (hb : b = b')
    (h : ∀ (i : Fin a) (j : Fin a'), (i : ℕ) = j →
      Option.map Fin.val (f i) = Option.map Fin.val (g j)) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := by
  subst ha hb
  exact congrArg _ (funext fun i => Option.map_injective Fin.val_injective (h i i rfl))

/-- Maps of pointed finite sets that are equal as arrows have the same values. -/
theorem map_val_eq_of_mk₁_eq {a b a' b' : ℕ} {f : FinPtd.of.{u} a ⟶ FinPtd.of b}
    {g : FinPtd.of.{u} a' ⟶ FinPtd.of b'} (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g)
    {i : Fin a} {j : Fin a'} (hij : (i : ℕ) = j) :
    Option.map Fin.val (f i) = Option.map Fin.val (g j) := by
  obtain rfl : a = a' := congrArg (fun F => FinPtd.card (ComposableArrows.obj' F 0)) h
  obtain rfl : b = b' := congrArg (fun F => FinPtd.card (ComposableArrows.obj' F 1)) h
  obtain rfl := Fin.ext hij
  obtain rfl : f = g := (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv h)
  rfl

section Chains

variable {B : Type v} [Bicategory.{w, w'} B] {l : SimplexCategory}

/-- The start of the edge of a chain is the edge of its start. -/
theorem firstNerve_app_cellEdge {x y : Chains B l} (F : x ⟶ y) :
    (firstNerve B l).app _ (cellEdge F) = cellEdge (Functor.obj F 0) := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · fin_cases i <;> rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    rfl

end Chains

variable {k : Type w} [Field k] {K : SSet.{w + 2}} {X X' : Diagrams K (RexOp.{w} k)}

/-- Transformations that keep the indices are between families of the same sizes. -/
theorem KeepsIndices.size_le {σ : X ⟶ X'} (hσ : KeepsIndices σ) (s : K _⦋0⦌) :
    (X.as.obj s).size ≤ (X'.as.obj s).size := by
  refine le_of_forall_lt fun i hi => ?_
  obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 (hσ s ⟨i, hi⟩)
  exact hj.symm.trans_lt j.2

/-- An isomorphism followed by its inverse and a map. -/
theorem inv_comp_app_app {V D S : SSet.{u}} (F : V ⟶ D) [IsIso F] (r : V ⟶ S) {n : ℕ}
    (e : V _⦋n⦌) : (inv F ≫ r).app _ (F.app _ e) = r.app _ e :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id_assoc F r) _) e

variable (k) in
/-- The projection of a row to the category of pointed finite sets depends on the starts of chains
alone. -/
theorem exists_proj : ∃ p : duskinNerve (RexOp.{w} k) ⟶ NFin.{w + 2},
    (∀ {x y : RexOp.{w} k} (f : x ⟶ y), p.app _ (cellEdge f) =
      ComposableArrows.mk₁ (baseMap (RexOp.proj k) f)) ∧
      ∀ l, firstNerve _ _ ≫ p = (rexProj k).app l := by
  have := isIso_firstNerve (B := RexOp.{w} k) rfl
  have h₁ : ∀ {x y : RexOp.{w} k} (f : x ⟶ y),
      (inv (firstNerve (RexOp.{w} k) ⦋0⦌) ≫ (rexProj k).app (op (zeroIndex 1))).app _
        (cellEdge f) = ComposableArrows.mk₁ (baseMap (RexOp.proj k) f) := fun f => by
    have h := firstNerve_app_cellEdge (B := RexOp.{w} k) (Chains.const ⦋0⦌ f)
    exact (congrArg _ h.symm).trans ((inv_comp_app_app _ _ _).trans
      (rowsProj_app_cellEdge (RexOp.proj k) (op (zeroIndex 1)) (Chains.const ⦋0⦌ f)))
  refine ⟨_, h₁, fun l => FieldTheoryResults.DefectTriple.nerve_hom_ext_of_edges fun e => ?_⟩
  obtain ⟨x, y, F, rfl⟩ : ∃ (x y : Chains (RexOp.{w} k) (l.unop 0)) (F : x ⟶ y), cellEdge F = e :=
    ⟨_, _, _, cellEdge_map e⟩
  exact (congrArg _ (firstNerve_app_cellEdge (B := RexOp.{w} k) F)).trans
    ((h₁ _).trans (rowsProj_app_cellEdge (RexOp.proj k) l F).symm)

variable {σ : X ⟶ X'} {τ : X' ⟶ X} {p : duskinNerve (RexOp.{w} k) ⟶ NFin.{w + 2}}
  (hp : ∀ {x y : RexOp.{w} k} (f : x ⟶ y), p.app _ (cellEdge f) =
    ComposableArrows.mk₁ (baseMap (RexOp.proj k) f))

include hp

/-- The arrows below the edges of a diagram of families. -/
theorem toHom_comp_app (X : Diagram K (RexOp.{w} k)) {a b : K _⦋0⦌} (e : Edge a b) :
    (X.toHom ≫ p).app _ e.edge = ComposableArrows.mk₁ (baseMap (RexOp.proj k) (X.map e)) :=
  (congrArg (p.app _) (toHom_app_edge X e)).trans (hp _)

/-- Diagrams over the same map to the category of pointed finite sets have the same maps of
indices. -/
theorem sameIndices_of_comp_eq (h : X.as.toHom ≫ p = X'.as.toHom ≫ p) : SameIndices X X' :=
  fun _ _ e _ _ => map_val_eq_of_mk₁_eq ((toHom_comp_app hp X.as e).symm.trans
    ((congrArg (fun φ : K ⟶ NFin.{w + 2} => φ.app _ e.edge) h).trans (toHom_comp_app hp X'.as e)))

/-- A transformation between diagrams of families with an inverse up to isomorphism that keeps the
indices is an equivalence over `N(Fin_*)`, in any model of the Duskin nerve. -/
theorem exists_homotopy_of_trans {V : SSet.{w + 2}} {F : V ⟶ duskinNerve (RexOp.{w} k)} [IsIso F]
    {q : V ⟶ NFin.{w + 2}} (hq : F ≫ p = q) (h : SameIndices X X') (hσ : KeepsIndices σ)
    (hτ : KeepsIndices τ) (η : σ ≫ τ ≅ 𝟙 X) (ε : τ ≫ σ ≅ 𝟙 X') :
    ∃ H : K ⊗ Δ[1] ⟶ V, ι₀ ≫ H ≫ F = X.as.toHom ∧ ι₁ ≫ H ≫ F = X'.as.toHom ∧
      H ≫ q = fst _ _ ≫ ι₀ ≫ H ≫ q ∧ ∀ x : K _⦋0⦌, IsEquivalenceEdge_o
        (Edge.mk' (H.app _ (K.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))) := by
  obtain ⟨Z, h₀, h₁, hZ⟩ := exists_homotopy_toHom σ
  have hs : ∀ s, (X.as.obj s).size = (X'.as.obj s).size := fun s =>
    le_antisymm (hσ.size_le s) (hτ.size_le s)
  have key : X'.as.toHom ≫ p = X.as.toHom ≫ p :=
    FieldTheoryResults.DefectTriple.nerve_hom_ext_of_edges fun e => (toHom_comp_app hp X'.as (.mk' e)).trans
      ((mk₁_finPtd_eq (hs _) (hs _) fun i j hij => h (.mk' e) i j hij).symm.trans
        (toHom_comp_app hp X.as (.mk' e)).symm)
  have hF : (Z ≫ inv F) ≫ F = Z := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨Z ≫ inv F, by rw [hF, h₀], by rw [hF, h₁], ?_, fun x => ?_⟩
  · rw [← hq, ← Category.assoc _ F, hF]
    have e₀ : ι₀ ≫ Z ≫ p = X.as.toHom ≫ p := by rw [← h₀, Category.assoc]
    have e₁ : ι₁ ≫ Z ≫ p = X'.as.toHom ≫ p := by rw [← h₁, Category.assoc]
    refine FieldTheoryResults.DefectTriple.nerve_cylinder_hom_ext (ι₀_fst_assoc _ _).symm
      ((e₁.trans (key.trans e₀.symm)).trans (ι₁_fst_assoc _ _).symm) fun x => ?_
    have hx : ComposableArrows.mk₁ (baseMap (RexOp.proj k) (σ.app x)) =
        ComposableArrows.mk₁ (baseMap (RexOp.proj k) (X.as.map (.id x))) := by
      rw [X.as.map_id]
      exact mk₁_finPtd_eq rfl (hs x).symm fun i j hij => (hσ x i).trans (congrArg some hij)
    exact ((congrArg (p.app _) (hZ x)).trans (hp _)).trans (hx.trans
      ((toHom_comp_app hp X.as (.id x)).symm.trans
        (congrArg (fun φ : K ⟶ NFin => φ.app _ (K.σ 0 x)) e₀).symm))
  · have h₁ : stdSimplex.objEquiv.symm (𝟙 _) = stdSimplex.objMk₁.{w + 2} (n := 1) 1 := by
      ext i
      fin_cases i <;> rfl
    have hE : ∀ {E E' : (duskinNerve (RexOp.{w} k)) _⦋1⦌}, E = E' →
        IsEquivalenceEdge_o (Edge.mk' E) → IsEquivalenceEdge_o (Edge.mk' E') := fun h h' => h ▸ h'
    exact isEquivalenceEdge_mk'_app (hE ((hZ x).symm.trans
      (congrArg (fun t => Z.app _ (K.σ 0 x, t)) h₁.symm))
        (isEquivalenceEdge_cellEdge (Diagrams.isoApp η x) (Diagrams.isoApp ε x))) (inv F)

omit hp

/-- Isomorphisms of multi-indices are unique. -/
theorem multiIso_hom_eq {n : ℕ} {I J : Fin n → SimplexCategory} (g g' : I ≅ J) : g.hom = g'.hom :=
  funext fun i => ((Iso.eq_comp_inv _).1 (congrArg Iso.hom (SimplexCategory.iso_eq_iso_refl
    (Pi.isoApp g i ≪≫ (Pi.isoApp g' i).symm))).symm).symm.trans (Category.id_comp _)

/-- Isomorphic multi-indices are equal. -/
theorem multiIso_eq {n : ℕ} {I J : Fin n → SimplexCategory} (g : I ≅ J) : I = J :=
  funext fun i => SimplexCategory.skeletal ⟨Pi.isoApp g i⟩

/-- An automorphism of a multi-index changes no map. -/
theorem overFunctor_map_comp {n : ℕ} {I : Fin n → SimplexCategory} (g : I ≅ I) {D : SSet.{u}}
    (φ : NDelta.over.{u} I ⟶ D) : (NDelta.overFunctor.{u} n).map g.hom ≫ φ = φ := by
  rw [multiIso_hom_eq g (Iso.refl _), Iso.refl_hom, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {N : Fin (1 + 1 + 1) → SimplexCategory}
  {J : Fin 1 → SimplexCategory} {X X' : Diagrams (NDelta.over.{w + 2} J) (RexOp.{w} k)}
  {σ : X ⟶ X'} {τ : X' ⟶ X}

/-- Let the first algebra of a point be the diagram `X`.  The points that are equivalent to an
algebra equivalent to `X` form the component of this point. -/
theorem isEquivalentToAlgebra_iff (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hj : (takeFunctor (1 + 1) 1).obj N (Fin.last 1) = ⦋0⦌)
    (hl : (dropFunctor (1 + 1) 1).obj N = zeroIndex 1)
    (g : (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj N) ≅ J) (h : SameIndices X X')
    (hσ : KeepsIndices σ) (hτ : KeepsIndices τ) (η : σ ≫ τ ≅ 𝟙 X) (ε : τ ≫ σ ≅ 𝟙 X')
    {a : RexAlgebra.{w} k J} (ha : a.1 = X'.as.toHom)
    {y y₀ : ((Y.obj (1 : ℕ)).obj (op N)) _⦋0⦌}
    (h₀ : firstAlgebra (((ι.app (1 : ℕ)).app (op N)).app _ y₀) ≫ firstNerve _ _ =
      (NDelta.overFunctor 1).map g.hom ≫ X.as.toHom) :
    IsEquivalentToAlgebra ι y a ↔ SSet.π₀.mk y = SSet.π₀.mk y₀ := by
  rw [IsEquivalentToAlgebra, ha]
  obtain rfl := multiIso_eq g
  replace h₀ := h₀.trans (overFunctor_map_comp g _)
  have := isIso_firstNerve (B := RexOp.{w} k) (congrFun hl 0)
  obtain ⟨p, hp, hp'⟩ := exists_proj k
  obtain ⟨H, H₀, H₁, hb, he⟩ := exists_homotopy_of_trans hp
    (F := firstNerve (RexOp.{w} k) ((dropFunctor (1 + 1) 1).obj N 0))
    (hp' (op ((dropFunctor (1 + 1) 1).obj N))) h hσ hτ η ε
  have e₀ := (cancel_mono (firstNerve (RexOp.{w} k) _)).1
    ((Category.assoc _ _ _).trans (H₀.trans h₀.symm))
  have hπ := RexOp.isSymmetricMonoidal_rowsProj k
  constructor
  · rintro ⟨y', g', hy, hy'⟩
    have e₁ := (cancel_mono (firstNerve (RexOp.{w} k) _)).1
      ((Category.assoc _ _ _).trans (H₁.trans (hy'.trans (overFunctor_map_comp g' _)).symm))
    exact hy.trans (π₀_mk_eq_of_firstAlgebra hπ hι hj e₀ e₁ hb he).symm
  · intro hy
    obtain ⟨y', hy', h'⟩ := exists_firstAlgebra_eq hπ hι hj hl e₀ hb he
    exact ⟨y', g, hy.trans hy', (congrArg (· ≫ _) h').trans
      ((Category.assoc _ _ _).trans (H₁.trans (overFunctor_map_comp g _).symm))⟩

/-- The diagram of the first algebra of a point has the same maps of indices as every other diagram
over the cut map. -/
theorem sameIndices_of_firstAlgebra (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hj : (takeFunctor (1 + 1) 1).obj N (Fin.last 1) = ⦋0⦌)
    (g : (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj N) ≅ J)
    {y : ((Y.obj (1 : ℕ)).obj (op N)) _⦋0⦌}
    (h : firstAlgebra (((ι.app (1 : ℕ)).app (op N)).app _ y) ≫ firstNerve _ _ =
      (NDelta.overFunctor 1).map g.hom ≫ X.as.toHom)
    (h' : ∀ p : duskinNerve (RexOp.{w} k) ⟶ NFin.{w + 2},
      (∀ {x y : RexOp.{w} k} (f : x ⟶ y), p.app _ (cellEdge f) = ComposableArrows.mk₁ f.index) →
        X'.as.toHom ≫ p = NDelta.overProj J ≫ NDelta.cut 1) : SameIndices X X' := by
  obtain rfl := multiIso_eq g
  obtain ⟨p, hp, hp'⟩ := exists_proj k
  refine sameIndices_of_comp_eq hp (Eq.trans ?_ (h' p hp).symm)
  exact (congrArg (· ≫ p) (h.trans (overFunctor_map_comp g _)).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hp' _)).trans
      (firstAlgebra_comp (RexOp.isSymmetricMonoidal_rowsProj k) hι hj y)))

/-- The points whose algebra is equivalent to an algebra of strings.  If the first algebra of a
point is written by the same collage as the algebra of strings, these points form its component. -/
theorem isEquivalentToAlgebra_strings_iff (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hj : (takeFunctor (1 + 1) 1).obj N (Fin.last 1) = ⦋0⦌)
    (hl : (dropFunctor (1 + 1) 1).obj N = zeroIndex 1) {n : ℕ}
    (g : (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj N) ≅ fun _ => ⦋n⦌)
    {B : Canon.Collage k (Fin (n + 1))} {X : Diagram (chainShape.{w + 2} n) (RexOp.{w} k)}
    (ρ : PointReading B X) {E : Type u} [Bicategory.{w, w + 1} E]
    [∀ x y : E, Preadditive (x ⟶ y)] [∀ x y : E, Linear k (x ⟶ y)] {x : Fin (n + 1) → E}
    {hx : HasRightExactComposition k x}
    (ρ' : PointReading B (HasRightExactComposition.strings (I := fun _ => ⦋n⦌) hx))
    {y y₀ : ((Y.obj (1 : ℕ)).obj (op N)) _⦋0⦌}
    (h₀ : firstAlgebra (((ι.app (1 : ℕ)).app (op N)).app _ y₀) ≫ firstNerve _ _ =
      (NDelta.overFunctor 1).map g.hom ≫ X.toHom) :
    IsEquivalentToAlgebra ι y (HasRightExactComposition.algebra (I := fun _ => ⦋n⦌) hx) ↔
      SSet.π₀.mk y = SSet.π₀.mk y₀ := by
  let X' : Diagrams (chainShape.{w + 2} n) (RexOp.{w} k) :=
    ⟨HasRightExactComposition.strings (I := fun _ => ⦋n⦌) hx⟩
  have h : SameIndices ⟨X⟩ X' :=
    sameIndices_of_firstAlgebra hι hj g h₀ fun _ hp => hx.strings_toHom_comp hp
  obtain ⟨σ, τ, hσ, hτ, ⟨η⟩, ⟨ε⟩⟩ := exists_equivalence_of_readings (X := ⟨X⟩) (Y := X') ρ ρ' h
  exact isEquivalentToAlgebra_iff hι hj hl g h hσ hτ η ε rfl h₀

end ComparisonTheorems.TCPresentation
