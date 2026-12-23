/-
A completion of underlying fold Segal spaces as a model of the Morita category.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.UnderlyingComparison
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ModelExistence

/-!
# A completion of underlying fold Segal spaces as a model of the Morita category

Let `Y` be a diagram of uple Segal spaces linked by levelwise weak equivalences to the diagram of
composite algebras of a good symmetric monoidal quasicategory.  The underlying fold Segal spaces
of this library are those of the other, defined by a universal property, up to levelwise weak
equivalence, provided that the construction is idempotent.  So a completion of them with an
injectively fibrant diagram is the category of a model of the Morita category.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_app_of_isUnderlyingNFold`: the comparison at one value.
* `HigherBord.MoritaFieldTheory.exists_moritaCategory_equivalence_of_map`: the model with its
  cells, `HigherBord.MoritaFieldTheory.exists_moritaCategory_equivalence`: the model.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite
open Canon (mapSpace)

namespace HigherCat.Bridge

variable {n : ℕ}

/-- Homotopic maps into an injectively fibrant diagram stay equal on components after composing
with a map of sources, so one of them is a levelwise equivalence if the other is. -/
theorem isWeakEquivalence_app_of_mk_eq {A B : NUpleSimplicialSpace.{u} n}
    (hB : Canon.IsInjectivelyFibrant B) {f g : A ⟶ B}
    (h : SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom g))
    (hg : ∀ K, IsWeakEquivalence (g.app K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (f.app K) :=
  forall_isWeakEquivalence_of_π₀_eq hB h.symm hg K

/-- **The comparison at one value.**  A map from the underlying fold Segal space of this library
to one with the universal property, compatible with the projections up to homotopy, is a levelwise
weak equivalence, provided that the projection is inverted by the construction. -/
theorem isWeakEquivalence_app_of_isUnderlyingNFold {Y U X : NUpleSimplicialSpace.{u} (n + 1)}
    {ι : U ⟶ X} (hι : Canon.MultiSimplicialSpace.IsUnderlyingNFold ι)
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hY : IsNUpleSegal Y)
    (hc : ∀ K, IsWeakEquivalence
      (((underlyingSegal (n + 1)).map ((underlyingSegalCounit (n + 1)).app Y)).app K))
    (w : Y ⟶ X) (hw : ∀ K, IsWeakEquivalence (w.app K))
    (g : (underlyingSegal (n + 1)).obj Y ⟶ U)
    (q : (underlyingSegal (n + 1)).obj Y ⟶ Canon.pathDiagram X)
    (h₀ : q ≫ Canon.pathDiagram.eval X 0 = g ≫ ι)
    (h₁ : q ≫ Canon.pathDiagram.eval X 1 = (underlyingSegalCounit (n + 1)).app Y ≫ w)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (g.app K) := by
  let US := underlyingSegal.{u} (n + 1)
  have kX := hι.fibrant_target.kanComplex_obj
  have kU := hι.fibrant_source.kanComplex_obj
  have hX : IsNUpleSegal X := (isNUpleSegal_iff_of_levelwise w kY kX hw).1 hY
  have sY := isNFoldSegal_underlyingSegal (n + 1) Y kY hY
  have sX := isNFoldSegal_underlyingSegal (n + 1) X kX hX
  have kUY : ∀ K, SSet.KanComplex ((US.obj Y).obj K) := fun K =>
    sY.1.kanComplex_obj 0 K.unop
  have kUX : ∀ K, SSet.KanComplex ((US.obj X).obj K) := fun K =>
    sX.1.kanComplex_obj 0 K.unop
  have sU : IsNFoldSegal U := isNFoldSegal_of_canon hι.isNFold
  have sUU := isNFoldSegal_underlyingSegal (n + 1) U kU sU.1
  -- the composite with the universal map is inverted by the construction
  have hev : ∀ (e : Fin 2) K, IsWeakEquivalence
      ((US.map (Canon.pathDiagram.eval X e)).app K) := fun e =>
    isWeakEquivalence_underlyingSegal_map_app (n + 1) _ _ _
      (Canon.pathDiagram.isInjectivelyFibrant hι.fibrant_target).kanComplex_obj kX fun K =>
        (isWeakEquivalence_iff _).1 (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval kX e K)
  have hq : ∀ K, IsWeakEquivalence ((US.map q).app K) := fun K => by
    refine IsWeakEquivalence.of_comp_right (hev 1 K) ?_
    rw [← NatTrans.comp_app, ← US.map_comp, h₁, US.map_comp, NatTrans.comp_app]
    exact (hc K).comp (isWeakEquivalence_underlyingSegal_map_app (n + 1) _ _ _ kY kX hw K)
  have hab : ∀ K, IsWeakEquivalence ((US.map g).app K ≫ (US.map ι).app K) := fun K => by
    rw [← NatTrans.comp_app, ← US.map_comp, ← h₀, US.map_comp, NatTrans.comp_app]
    exact (hq K).comp (hev 0 K)
  -- the universal property gives a map the other way
  obtain ⟨c', hc'⟩ := (hι.universal _ (canon_isNFoldSegalSpace sX kUX)).bijective_mapπ₀.2
    (SSet.π₀.mk (mapSpace.ofHom ((underlyingSegalCounit (n + 1)).app X)))
  obtain ⟨φ, rfl⟩ := c'.mk_surjective
  obtain ⟨c, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc'
  have hbc : SSet.π₀.mk (mapSpace.ofHom (US.map ι ≫ c)) =
      SSet.π₀.mk (mapSpace.ofHom ((underlyingSegalCounit (n + 1)).app U)) := by
    refine (hι.universal (US.obj U) (canon_isNFoldSegalSpace
      sUU
      fun K => sUU.1.kanComplex_obj 0 K.unop)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.postcomp_ofHom, mapSpace.postcomp_ofHom,
      Category.assoc, mapSpace.π₀_mk_ofHom_comp_left (US.map ι) hc']
    exact congrArg (fun f => SSet.π₀.mk (mapSpace.ofHom f))
      ((underlyingSegalCounit (n + 1)).naturality ι)
  have hU := isWeakEquivalence_underlyingSegalCounit_app_app (n + 1) U kU sU.2
  have ha : IsWeakEquivalence ((US.map g).app K) :=
    isWeakEquivalence_of_comp_of_comp (g := c.app K) (hab K)
      (isWeakEquivalence_app_of_mk_eq hι.fibrant_source hbc hU K)
  have hn := congrArg (fun t => NatTrans.app t K) ((underlyingSegalCounit (n + 1)).naturality g)
  simp only [NatTrans.comp_app, Functor.id_map] at hn
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_underlyingSegalCounit_app_app (n + 1) _ kUY sY.2 K) ?_
  rw [← hn]
  exact ha.comp (hU K)

end HigherCat.Bridge

namespace HigherBord.MoritaFieldTheory

open HigherCat HigherCat.Bridge

variable {n : ℕ}

/-- A map of diagrams out of the diagram of a functor, at one value. -/
private def atLevel {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {Z : Canon.GammaSpace.{u} n}
    (φ : toGammaSpace A ⟶ Z) (m : ℕ) : A.obj m ⟶ Z.level m :=
  (toGammaSpaceLevel A m).inv ≫ Functor.whiskerLeft (Prod.sectR (Canon.SegalGamma.mk m) _) φ

private theorem atLevel_app {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {Z : Canon.GammaSpace.{u} n} (φ : toGammaSpace A ⟶ Z) (m : ℕ)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (atLevel φ m).app K = φ.app (Canon.SegalGamma.mk m, K) :=
  Category.id_comp _

/-- The restriction along the image of `h` is a weak equivalence if those along the images of
`g`, of `f` and of the two ends of a homotopy from `g ≫ h` to `f` are. -/
private theorem isWeakEquivalence_precomp_map {C : Type} [SmallCategory C] {D : Type}
    [SmallCategory D] (R : (C ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u}) (W : D ⥤ SSet.{u})
    {A₀ A₁ A₂ P : C ⥤ SSet.{u}} {g : A₀ ⟶ A₁} {h : A₁ ⟶ A₂} {f : A₀ ⟶ A₂}
    {r : A₀ ⟶ P} {e₀ e₁ : P ⟶ A₂} (hr₀ : r ≫ e₀ = g ≫ h) (hr₁ : r ≫ e₁ = f)
    (hg : Canon.IsWeakEquivalence (mapSpace.precomp (R.map g) W))
    (h₀ : Canon.IsWeakEquivalence (mapSpace.precomp (R.map e₀) W))
    (h₁ : Canon.IsWeakEquivalence (mapSpace.precomp (R.map e₁) W))
    (hf : Canon.IsWeakEquivalence (mapSpace.precomp (R.map f) W)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (R.map h) W) := by
  rw [← hr₁, R.map_comp, mapSpace.precomp_comp] at hf
  have hgh : Canon.IsWeakEquivalence (mapSpace.precomp (R.map (g ≫ h)) W) := by
    rw [← hr₀, R.map_comp, mapSpace.precomp_comp]
    exact h₀.comp ((Canon.IsWeakEquivalence.comp_iff_right h₁).1 hf)
  rw [R.map_comp, mapSpace.precomp_comp] at hgh
  exact (Canon.IsWeakEquivalence.comp_iff_left hg).1 hgh

/-- **The model on a given fibrant model of the composite algebras, with its cells.**  If `X` is
a fibrant model of the composite algebras of a good `S`, `Y` maps to `X` by a levelwise weak
equivalence `w` and `B` is a completion of the underlying fold Segal spaces of `Y` with
injectively fibrant diagram, then a model of the Morita category of `S` has a category levelwise
weakly equivalent to the diagram of `B`, and every cell of it comes from a cell of the underlying
fold Segal spaces of `Y` whose image under `w` lies over the component of its composite
algebras. -/
theorem exists_moritaCategory_equivalence_of_map {n : ℕ}
    {S : Canon.SymmetricMonoidalQuasicategory.{u + 1}}
    (hS : S.IsGood) {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hY : ∀ m, IsNUpleSegal (Y.obj m))
    (hidem : ∀ m K, IsWeakEquivalence (((underlyingSegal (n + 1)).map
      ((underlyingSegalCounit (n + 1)).app (Y.obj m))).app K))
    (i : Y ⋙ underlyingSegal (n + 1) ⟶ B) (hi : ∀ m, IsCompletion (i.app m))
    (hB : Canon.IsInjectivelyFibrant (toGammaSpace B))
    {X : Canon.GammaSpace.{u + 1} (n + 1)} (hX : Canon.IsInjectivelyFibrant X)
    {j : S.moritaGamma n ⟶ X} (hj : Canon.IsLevelwiseWeakEquivalence j)
    {w : toGammaSpace Y ⟶ X} (hw : Canon.IsLevelwiseWeakEquivalence w) :
    ∃ (M : Canon.MoritaCategory S n) (ψ : M.category ⟶ toGammaSpace B),
      Canon.IsLevelwiseWeakEquivalence ψ ∧
      ∀ (K : Canon.MultiSimplex (n + 1))
        (a : (M.category.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌)
        (c : ((S.moritaGamma n).obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌),
        M.IsCellOf a c →
          ∃ y : ((toGammaSpace (Y ⋙ underlyingSegal (n + 1))).obj
              (Canon.SegalGamma.mk 1, op K)) _⦋0⦌,
            SSet.π₀.mk (((toGammaSpaceMap i).app (Canon.SegalGamma.mk 1, op K)).app (op ⦋0⦌) y) =
                SSet.π₀.mk ((ψ.app (Canon.SegalGamma.mk 1, op K)).app (op ⦋0⦌) a) ∧
              SSet.π₀.mk ((w.app (Canon.SegalGamma.mk 1, op K)).app (op ⦋0⦌)
                  (((toGammaSpaceMap (Functor.whiskerLeft Y (underlyingSegalCounit (n + 1)))).app
                    (Canon.SegalGamma.mk 1, op K)).app (op ⦋0⦌) y)) =
                SSet.π₀.mk ((j.app (Canon.SegalGamma.mk 1, op K)).app (op ⦋0⦌) c) := by
  have kY : ∀ m K, SSet.KanComplex ((Y.obj m).obj K) := fun m K =>
    (hY m).kanComplex_obj 0 K.unop
  obtain ⟨U, ι, hU, hι, -, -, huniv⟩ := Canon.vertexProducts.exists_underlying
    hX fun a => (hS.isNUpleSegalSpace_moritaGamma n a.card).of_levelwise
      (F := Functor.whiskerLeft (Prod.sectR a _) j) (fun _ => hj _)
      fun _ => hX.kanComplex_obj _
  -- the underlying fold Segal spaces compare
  let UY := toGammaSpace (Y ⋙ underlyingSegal (n + 1))
  have kUY : ∀ m K, SSet.KanComplex (((underlyingSegal (n + 1)).obj (Y.obj m)).obj K) :=
    fun m K => (isNUpleSegal_underlyingSegal (n + 1) _ (kY m) (hY m)).kanComplex_obj 0 K.unop
  have sUY : ∀ m, (UY.level m).IsNFoldSegalSpace := fun m =>
    (canon_isNFoldSegalSpace (isNFoldSegal_underlyingSegal (n + 1) _ (kY m) (hY m))
      (kUY m)).of_levelwise (F := (toGammaSpaceLevel (Y ⋙ underlyingSegal (n + 1)) m).inv)
      (fun K => Canon.IsWeakEquivalence.of_isIso
        ((toGammaSpaceLevel (Y ⋙ underlyingSegal (n + 1)) m).inv.app K))
      fun K => kUY m K
  let ε : Y ⋙ underlyingSegal (n + 1) ⟶ Y :=
    Functor.whiskerLeft Y (underlyingSegalCounit (n + 1))
  obtain ⟨c, hc⟩ := (huniv UY fun i x =>
    (sUY x.obj.1.card).essentiallyConstant i x.obj.2.unop x.property).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom (toGammaSpaceMap ε ≫ w)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc
  obtain ⟨q, h₀, h₁⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hX hc
  have hg : Canon.IsLevelwiseWeakEquivalence g := by
    rintro ⟨m, K⟩
    refine (isWeakEquivalence_iff _).2 ?_
    have h := isWeakEquivalence_app_of_isUnderlyingNFold (hι m) (kY m.card) (hY m.card)
      (hidem m.card) (atLevel w m.card) (fun K => (atLevel_app w m.card K).symm ▸
        (isWeakEquivalence_iff _).1 (hw _)) (atLevel g m.card) (atLevel q m.card) ?_ ?_ K
    · rw [atLevel_app] at h
      exact h
    · refine NatTrans.ext (funext fun K => ?_)
      have := congrArg (fun t => NatTrans.app t (m, K)) h₀
      simp only [NatTrans.comp_app] at this ⊢
      exact this
    · refine NatTrans.ext (funext fun K => ?_)
      have := congrArg (fun t => NatTrans.app t (m, K)) h₁
      simp only [NatTrans.comp_app] at this ⊢
      exact this
  -- the completion of the model
  obtain ⟨h, hh⟩ := mapSpace.exists_comp_eq_of_levelwise hB hg (toGammaSpaceMap i)
  obtain ⟨r, hr₀, hr₁⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hB hh
  have hcomp : Canon.GammaSpace.IsCompletion h := ⟨fun m => by
    have cB : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace ((toGammaSpace B).level m) :=
      (canon_isCompleteNFoldSegalSpace (hi m).2.1).of_levelwise
        (F := (toGammaSpaceLevel B m).inv)
        (fun K => Canon.IsWeakEquivalence.of_isIso ((toGammaSpaceLevel B m).inv.app K))
        fun K => hB.kanComplex_obj _
    refine ⟨(hι (Canon.SegalGamma.mk m)).isNFold, cB, fun Z hZ hZ' => ?_⟩
    let R := (Functor.whiskeringLeft _ _ SSet.{u + 1}).obj
      (Prod.sectR (Canon.SegalGamma.mk m) (Canon.MultiSimplex (n + 1))ᵒᵖ)
    have hev : ∀ e, Canon.IsWeakEquivalence
        (mapSpace.precomp (R.map (Canon.pathDiagram.eval (toGammaSpace B) e)) Z) := fun e =>
      mapSpace.isWeakEquivalence_precomp_of_levelwise
        (fun K => Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hB.kanComplex_obj e _) hZ'
    have hi' : Canon.IsWeakEquivalence (mapSpace.precomp (R.map (toGammaSpaceMap i)) Z) := by
      have key : R.map (toGammaSpaceMap i) =
          (toGammaSpaceLevel (Y ⋙ underlyingSegal (n + 1)) m).hom ≫ i.app m ≫
            (toGammaSpaceLevel B m).inv := by
        refine NatTrans.ext (funext fun K => ?_)
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      rw [key]
      erw [mapSpace.precomp_comp, mapSpace.precomp_comp]
      exact ((mapSpace.isWeakEquivalence_precomp_of_levelwise
        (fun K => Canon.IsWeakEquivalence.of_isIso ((toGammaSpaceLevel B m).inv.app K)) hZ').comp
          (isWeakEquivalence_precomp_of_isCompletion_of_kan (hi m) (kUY m)
            (fun K => (hi m).2.1.2.1 K.unop) hZ hZ')).comp
        (mapSpace.isWeakEquivalence_precomp_of_levelwise (fun K => Canon.IsWeakEquivalence.of_isIso
          ((toGammaSpaceLevel (Y ⋙ underlyingSegal (n + 1)) m).hom.app K)) hZ')
    exact isWeakEquivalence_precomp_map R Z hr₀ hr₁
      (mapSpace.isWeakEquivalence_precomp_of_levelwise (fun K => hg _) hZ') (hev 0) (hev 1) hi'⟩
  refine ⟨
    { uple := X, fold := U, completion := toGammaSpace B, category := toGammaSpace B
      toUple := j, fromFold := ι, toCompletion := h, toCategory := 𝟙 _
      toUple_equivalence := hj
      fromFold_universal := ⟨fun a => (hS.isNUpleSegalSpace_moritaGamma n a).of_levelwise
        (F := Functor.whiskerLeft (Prod.sectR (Canon.SegalGamma.mk a) _) j) (fun _ => hj _)
        fun _ => hX.kanComplex_obj _, fun a => hι (Canon.SegalGamma.mk a)⟩
      toCompletion_universal := hcomp
      toCategory_equivalence := fun _ => Canon.IsWeakEquivalence.id _
      category_fibrant := hB }, 𝟙 _, fun _ => Canon.IsWeakEquivalence.id _, fun K a c hac => ?_⟩
  obtain ⟨yU, hy₁, hy₂⟩ := hac
  let p : Canon.SegalGamma × (Canon.MultiSimplex (n + 1))ᵒᵖ := (Canon.SegalGamma.mk 1, op K)
  obtain ⟨y, hy⟩ := (hg p).bijective_mapπ₀.2 (SSet.π₀.mk yU)
  obtain ⟨y, rfl⟩ := y.mk_surjective
  rw [SSet.mapπ₀_mk] at hy
  refine ⟨y, ?_, ?_⟩
  · refine Eq.trans ?_ hy₂
    refine ((mapSpace.isHomotopic_app_of_π₀_eq hB hh p).π₀_mk_eq y).symm.trans ?_
    exact π₀_mk_app_eq (h.app p) hy
  · refine Eq.trans ?_ hy₁
    refine ((mapSpace.isHomotopic_app_of_π₀_eq hX hc p).π₀_mk_eq y).symm.trans ?_
    exact π₀_mk_app_eq (ι.app p) hy


/-- **A completion with fibrant diagram is the category of a model.**  If `Y` is linked to the
composite algebras of a good `S` and `B` is a completion of its underlying fold Segal spaces with
injectively fibrant diagram, then a model of the Morita category of `S` has a category levelwise
weakly equivalent to the diagram of `B`. -/
theorem exists_moritaCategory_equivalence {n : ℕ}
    {S : Canon.SymmetricMonoidalQuasicategory.{u + 1}}
    (hS : S.IsGood) {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hY : ∀ m, IsNUpleSegal (Y.obj m))
    (hlink : Relation.EqvGen (fun A A' : Canon.GammaSpace.{u + 1} (n + 1) =>
      (∀ p, SSet.KanComplex (A.obj p)) ∧ (∀ p, SSet.KanComplex (A'.obj p)) ∧
        ∃ f : A ⟶ A', Canon.IsLevelwiseWeakEquivalence f) (toGammaSpace Y) (S.moritaGamma n))
    (hidem : ∀ m K, IsWeakEquivalence (((underlyingSegal (n + 1)).map
      ((underlyingSegalCounit (n + 1)).app (Y.obj m))).app K))
    (i : Y ⋙ underlyingSegal (n + 1) ⟶ B) (hi : ∀ m, IsCompletion (i.app m))
    (hB : Canon.IsInjectivelyFibrant (toGammaSpace B)) :
    ∃ (M : Canon.MoritaCategory S n) (ψ : M.category ⟶ toGammaSpace B),
      Canon.IsLevelwiseWeakEquivalence ψ := by
  have kS : ∀ p, SSet.KanComplex ((S.moritaGamma n).obj p) := fun p =>
    (hS.isNUpleSegalSpace_moritaGamma n p.1.card).isKan p.2
  obtain ⟨X, j, -, hX, hj⟩ := Canon.InjectiveReplacement.exists_replacement kS
  -- the link gives a map to the fibrant model
  have hP : ∀ A A' : Canon.GammaSpace.{u + 1} (n + 1),
      (∀ p, SSet.KanComplex (A.obj p)) ∧ (∀ p, SSet.KanComplex (A'.obj p)) ∧
        (∃ f : A ⟶ A', Canon.IsLevelwiseWeakEquivalence f) →
      ((∃ e : A ⟶ X, Canon.IsLevelwiseWeakEquivalence e) ↔
        ∃ e : A' ⟶ X, Canon.IsLevelwiseWeakEquivalence e) := by
    rintro A A' ⟨-, -, f, hf⟩
    refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ⟨f ≫ e, fun p => (hf p).comp (he p)⟩⟩
    obtain ⟨e', he'⟩ := mapSpace.exists_comp_eq_of_levelwise hX hf e
    exact ⟨e', fun p => (Canon.IsWeakEquivalence.comp_iff_right (hf p)).1
      ((he p).congr_isHomotopic (mapSpace.isHomotopic_app_of_π₀_eq hX he' p).symm)⟩
  obtain ⟨w, hw⟩ := ((⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ :
      Equivalence fun A A' : Canon.GammaSpace.{u + 1} (n + 1) =>
        ((∃ e : A ⟶ X, Canon.IsLevelwiseWeakEquivalence e) ↔
          ∃ e : A' ⟶ X, Canon.IsLevelwiseWeakEquivalence e)).eqvGen_iff.1
    (Relation.EqvGen.mono hP _ _ hlink)).2 ⟨j, hj⟩
  obtain ⟨M, ψ, hψ, -⟩ :=
    exists_moritaCategory_equivalence_of_map hS hY hidem i hi hB hX hj hw
  exact ⟨M, ψ, hψ⟩

end HigherBord.MoritaFieldTheory

end
