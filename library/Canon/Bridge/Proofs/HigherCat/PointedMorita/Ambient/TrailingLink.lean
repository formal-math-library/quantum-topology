import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SpreadFamily

/-!
# The trailing link

With good relative tensor products, at the indices with `r` trailing algebra directions of length
zero the Morita category of a symmetric monoidal quasicategory in `k + r` directions is that in
`k` directions of the algebras of the shape of the maps into `([0], …, [0])`, naturally in the
finite pointed set and the indices.

## Main definitions

* `Canon.MultiSimplex.trailingIndex`
* `Canon.SymmetricMonoidalQuasicategory.trailingShape`
* `Canon.SymmetricMonoidalQuasicategory.trailingLink`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isMoritaFamily_gridDiagram_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

namespace MultiSimplex

variable (k r : ℕ)

/-- The indices in `k` algebra directions and the parameter as indices in `k + r` algebra
directions and the parameter, of length zero in the last `r` of these. -/
def trailingIndex : MultiSimplex (k + 1) ⥤ MultiSimplex (k + r + 1) :=
  Functor.pi' (Fin.lastCases (Pi.eval _ (Fin.last k))
    (Fin.addCases (fun i ↦ Pi.eval _ i.castSucc) fun _ ↦ (Functor.const _).obj ⦋0⦌))

theorem trailingIndex_eval_last :
    trailingIndex k r ⋙ Pi.eval _ (Fin.last (k + r)) =
      Pi.eval (fun _ ↦ SimplexCategory) (Fin.last k) := by
  rw [trailingIndex, Functor.pi'_eval, Fin.lastCases_last]

theorem trailingIndex_eval_castAdd (i : Fin k) :
    trailingIndex k r ⋙ Pi.eval _ (Fin.castAdd r i).castSucc =
      Pi.eval (fun _ ↦ SimplexCategory) i.castSucc := by
  rw [trailingIndex, Functor.pi'_eval, Fin.lastCases_castSucc, Fin.addCases_left]

theorem trailingIndex_eval_natAdd (i : Fin r) :
    trailingIndex k r ⋙ Pi.eval _ (Fin.natAdd k i).castSucc =
      (Functor.const (MultiSimplex (k + 1))).obj ⦋0⦌ := by
  rw [trailingIndex, Functor.pi'_eval, Fin.lastCases_castSucc, Fin.addCases_right]

theorem trailingIndex_outer :
    trailingIndex k r ⋙ firstIndices (k + r) ⋙ outerProj k r = firstIndices k :=
  CategoryTheory.Functor.ext
    (fun v ↦ funext fun i ↦ Functor.congr_obj (trailingIndex_eval_castAdd k r i) v)
    fun v v' g ↦ funext fun i ↦ by
      simp only [Pi.comp_apply]
      erw [CategoryTheory.Functor.eqToHom_proj, CategoryTheory.Functor.eqToHom_proj]
      exact Functor.congr_hom (trailingIndex_eval_castAdd k r i) g

theorem trailingIndex_outer_obj (v : MultiSimplex (k + 1)) :
    (outerProj k r).obj ((firstIndices (k + r)).obj ((trailingIndex k r).obj v)) =
      (firstIndices k).obj v :=
  Functor.congr_obj (trailingIndex_outer k r) v

theorem trailingIndex_last (v : MultiSimplex (k + 1)) :
    (trailingIndex k r).obj v (Fin.last (k + r)) = v (Fin.last k) :=
  Functor.congr_obj (trailingIndex_eval_last k r) v

theorem trailingIndex_inner (v : MultiSimplex (k + 1)) :
    (innerProj k r).obj ((firstIndices (k + r)).obj ((trailingIndex k r).obj v)) = zero r :=
  funext fun i ↦ Functor.congr_obj (trailingIndex_eval_natAdd k r i) v

/-- Any two maps into indices of length zero are equal. -/
theorem hom_zero_ext {v : MultiSimplex r} (f g : v ⟶ zero r) : f = g :=
  funext fun _ ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))

variable {k r} {w w' : MultiSimplex (k + r)} {a a' : MultiSimplex k} {z : MultiSimplex r}

/-- Splitting into blocks commutes with maps of the blocks. -/
theorem twoBlockMap_naturality {ea : (outerProj k r).obj w = a} {ez : (innerProj k r).obj w = z}
    {ea' : (outerProj k r).obj w' = a'} {ez' : (innerProj k r).obj w' = z} {g : w' ⟶ w}
    {ga : a' ⟶ a} (ho : (outerProj k r).map g ≫ eqToHom ea = eqToHom ea' ≫ ga)
    (hi : (innerProj k r).map g ≫ eqToHom ez = eqToHom ez') {P P₀ P' P₀' : SSet.{0}}
    {ε : P ⟶ P₀} {ε' : P' ⟶ P₀'} {f : P' ⟶ P} {f₀ : P₀' ⟶ P₀} (hf : f ≫ ε = ε' ≫ f₀)
    {m : SimplexCategoryᵒᵖ} (x : (nerve (Over w')ᵒᵖ ⊗ P').obj m) :
    (twoBlockMap ea ez ε).app m (((nerveMap (Over.map g).op).app m x.1, f.app m x.2) :
        (nerve (Over w)ᵒᵖ ⊗ P).obj m) =
      (((nerveMap (Over.map ga).op).app m ((twoBlockMap ea' ez' ε').app m x).1.1,
        f₀.app m ((twoBlockMap ea' ez' ε').app m x).1.2),
        ((twoBlockMap ea' ez' ε').app m x).2) := by
  have h₂ : ε.app m (f.app m x.2) = f₀.app m (ε'.app m x.2) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf m) x.2
  have hA : Over.map g ⋙ Over.post (outerProj k r) ⋙ Over.map (eqToHom ea) =
      (Over.post (outerProj k r) ⋙ Over.map (eqToHom ea')) ⋙ Over.map ga := by
    rw [← Functor.assoc, ← post_comp_map, Functor.assoc, Functor.assoc, ← Over.mapComp_eq,
      ← Over.mapComp_eq, ho]
  have hB : Over.map g ⋙ Over.post (innerProj k r) ⋙ Over.map (eqToHom ez) =
      Over.post (innerProj k r) ⋙ Over.map (eqToHom ez') := by
    rw [← Functor.assoc, ← post_comp_map, Functor.assoc, ← Over.mapComp_eq, hi]
  have h₁ : (nerveMap (Over.post (outerProj k r) ⋙ Over.map (eqToHom ea)).op).app m
      ((nerveMap (Over.map g).op).app m x.1) = (nerveMap (Over.map ga).op).app m
        ((nerveMap (Over.post (outerProj k r) ⋙ Over.map (eqToHom ea')).op).app m x.1) :=
    congrArg (fun Φ ↦ (nerveMap (Functor.op Φ)).app m x.1) hA
  have h₃ : (nerveMap (Over.post (innerProj k r) ⋙ Over.map (eqToHom ez)).op).app m
      ((nerveMap (Over.map g).op).app m x.1) =
        (nerveMap (Over.post (innerProj k r) ⋙ Over.map (eqToHom ez')).op).app m x.1 :=
    congrArg (fun Φ ↦ (nerveMap (Functor.op Φ)).app m x.1) hB
  rw [twoBlockMap_app ea' ez' ε' x]
  exact (twoBlockMap_app ea ez ε _).trans (Prod.ext (Prod.ext h₁ h₂) h₃)

end MultiSimplex

namespace SymmetricMonoidalQuasicategory

open NerveSection

variable (S : SymmetricMonoidalQuasicategory.{u}) {n k r : ℕ} {j j' : SegalGamma}

/-- With good relative tensor products a family of composite algebras is one of algebras, composite
at every parameter, which is an equivalence in the direction of the simplices. -/
theorem isMoritaFamily_gridDiagram_iff (hn : 1 ≤ n)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {v : MultiSimplex (n + 1)}
    {q : SimplexCategory} (s : NerveSection (moritaProjection v q) ((S.gridDiagram n).obj j)) :
    IsMoritaFamily (S.gridDiagram n) s ↔
      (∀ i l, (s.atVertex i l).PreservesCocartesian (inert n)) ∧
      (∀ e : (moritaDomain v q) _⦋1⦌,
        (∃ a, e.1 = (nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        (∃ b, e.2.1 = (SSet.stdSimplex.obj _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))) ∧
      ∀ i l, IsCompositeAlgebra (s.atVertex i l) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun i l ↦ ?_⟩, fun h ↦ ?_⟩
  · have := h.2.2 (𝟙 j) (𝟙 v) i l
    rwa [CategoryTheory.Functor.map_id, NerveSection.transport_id] at this
  · refine S.hasStableFamilies_gridDiagram_of_good hn hgood j _
      ⟨h.1, h.2.1, fun {_} _ {v'} g i l ↦ ?_⟩
    let i' : Fin ((v (Fin.last n)).len + 1) := (g (Fin.last n)).toOrderHom i
    have e : (s.transport (𝟙 _) g (𝟙 q)).atVertex i l =
        (s.atVertex i' l).pullback (nerveMap (Over.map ((firstIndices n).map g)).op) := by
      refine NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)
      rfl
    exact Eq.mpr (congrArg IsCompositeAlgebra e)
      (S.isCompositeAlgebra_pullback_of_good hn hgood (h.1 i' l) (h.2.2 i' l) _)

variable {w w' : MultiSimplex (k + r)} {a a' : MultiSimplex k} {z : MultiSimplex r}
  {ea : (outerProj k r).obj w = a} {ez : (innerProj k r).obj w = z}
  {ea' : (outerProj k r).obj w' = a'} {ez' : (innerProj k r).obj w' = z}
  {P P₀ P' P₀' : SSet.{0}} {ε : P ⟶ P₀} {ε' : P' ⟶ P₀'}

/-- Spreading commutes with maps of finite pointed sets, of indices and of parameters. -/
theorem spreadFamily_transport {g : w' ⟶ w} {ga : a' ⟶ a}
    (ho : (outerProj k r).map g ≫ eqToHom ea = eqToHom ea' ≫ ga)
    (hi : (innerProj k r).map g ≫ eqToHom ez = eqToHom ez') {f : P' ⟶ P} {f₀ : P₀' ⟶ P₀}
    (hf : f ≫ ε = ε' ≫ f₀) (φ : j ⟶ j')
    (s : NerveSection (fst (nerve (Over a)ᵒᵖ) P₀ ≫ nerveMap (Over.forget a).op)
      (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).obj j)) :
    ((S.spreadFamily ea ez ε s).push ((S.gridDiagram (k + r)).map φ)).pullback
        (nerveMap (Over.map g).op ⊗ₘ f) =
      S.spreadFamily ea' ez' ε'
        ((s.push (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).map φ)).pullback
          (nerveMap (Over.map ga).op ⊗ₘ f₀)) := by
  refine NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)
  let F' := (S.gridDiagram (k + r)).obj j'
  let y : (nerve (Over w)ᵒᵖ ⊗ P).obj m := ((nerveMap (Over.map g).op).app m x.1, f.app m x.2)
  let η := (joinSplitHom k r).app ((Over.forget w').op.obj
    (show ComposableArrows (Over w')ᵒᵖ m.unop.len from x.1).right)
  have h₁ : (((S.spreadFamily ea ez ε s).push ((S.gridDiagram (k + r)).map φ)).pullback
      (nerveMap (Over.map g).op ⊗ₘ f)).app x =
      (F'.map η).app m (((S.joinSection s).push ((S.gridDiagram (k + r)).map φ)).app
        ((twoBlockMap ea ez ε).app m y)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (((S.gridDiagram (k + r)).map φ).naturality η) m) _
  let s' := s.push (((S.shapeAlgebras (nerveMap (Over.forget z).op)).gridDiagram k).map φ)
  let ψ := nerveMap (Over.map ga).op ⊗ₘ f₀
  have h₂ : ((S.joinSection s).push ((S.gridDiagram (k + r)).map φ)).app
      ((twoBlockMap ea ez ε).app m y) = (S.joinSection s').app ((twoBlockMap ea ez ε).app m y) :=
    (congrArg (fun R : NerveSection _ ((S.gridDiagram (k + r)).obj j') ↦
      R.app ((twoBlockMap ea ez ε).app m y)) (S.joinSection_push s φ)).symm
  refine h₁.trans ((congrArg ((F'.map η).app m) h₂).trans
    (Eq.trans ?_ (S.spreadFamily_app ea' ez' ε' (s'.pullback ψ) x).symm))
  refine congrArg ((F'.map η).app m) ?_
  have hy : (twoBlockMap ea ez ε).app m y =
      (ψ ▷ nerve (Over z)ᵒᵖ).app m ((twoBlockMap ea' ez' ε').app m x) :=
    twoBlockMap_naturality ho hi hf x
  refine Eq.trans ?_ (congrArg (fun R : NerveSection _ ((S.gridDiagram (k + r)).obj j') ↦
    R.app ((twoBlockMap ea' ez' ε').app m x)) (S.joinSection_pullback ψ s')).symm
  exact eq_of_heq (app_congr_heq (S.joinSection s') hy)

variable (r)

/-- The shape of the maps into `r` indices of length zero. -/
noncomputable abbrev trailingShape :
    nerve (Over (MultiSimplex.zero r))ᵒᵖ ⟶ nerve (MultiSimplex r)ᵒᵖ :=
  nerveMap (Over.forget (MultiSimplex.zero r)).op

variable {r} (k r)

/-- The parameters at an index with trailing zeros. -/
noncomputable abbrev trailingParameters (v : MultiSimplex (k + 1)) (q : SimplexCategory) :
    SSet.stdSimplex.{0}.obj ((trailingIndex k r).obj v (Fin.last (k + r))) ⊗
        SSet.stdSimplex.obj q ⟶
      SSet.stdSimplex.obj (v (Fin.last k)) ⊗ SSet.stdSimplex.obj q :=
  SSet.stdSimplex.map (eqToHom (trailingIndex_last k r v)) ⊗ₘ 𝟙 _

/-- A family of algebras of the trailing shape as a family at the index with trailing zeros. -/
noncomputable abbrev trailingFamily {v : MultiSimplex (k + 1)} {q : SimplexCategory}
    (s : NerveSection (moritaProjection v q)
      (((S.shapeAlgebras (trailingShape r)).gridDiagram k).obj j)) :
    NerveSection (moritaProjection ((trailingIndex k r).obj v) q) ((S.gridDiagram (k + r)).obj j) :=
  S.spreadFamily (trailingIndex_outer_obj k r v) (trailingIndex_inner k r v)
    (trailingParameters k r v q) s

/-- Spreading over trailing zeros commutes with all maps. -/
theorem trailingFamily_transport {v v' : MultiSimplex (k + 1)} {q q' : SimplexCategory}
    (φ : j ⟶ j') (g : v' ⟶ v) (h : q' ⟶ q)
    (s : NerveSection (moritaProjection v q)
      (((S.shapeAlgebras (trailingShape r)).gridDiagram k).obj j)) :
    (S.trailingFamily k r s).transport ((S.gridDiagram (k + r)).map φ)
        ((trailingIndex k r).map g) h =
      S.trailingFamily k r
        (s.transport (((S.shapeAlgebras (trailingShape r)).gridDiagram k).map φ) g h) := by
  refine S.spreadFamily_transport ?_ (hom_zero_ext _ _ _) ?_ φ s
  · exact (Iso.eq_comp_inv (eqToIso (trailingIndex_outer_obj k r v))).1
      ((Functor.congr_hom (trailingIndex_outer k r) g).trans
      (Category.assoc _ _ _).symm)
  · refine (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (Eq.trans ?_
      (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm)
    rw [Category.id_comp, Category.comp_id]
    refine congrArg (· ⊗ₘ _) ((SSet.stdSimplex.map_comp _ _).symm.trans
      ((congrArg SSet.stdSimplex.map ?_).trans (SSet.stdSimplex.map_comp _ _)))
    exact (Iso.eq_comp_inv (eqToIso (trailingIndex_last k r v))).1
      ((Functor.congr_hom (trailingIndex_eval_last k r) g).trans (Category.assoc _ _ _).symm)

instance isIso_trailingParameters (v : MultiSimplex (k + 1)) (q : SimplexCategory) :
    IsIso (trailingParameters k r v q) :=
  have : IsIso (SSet.stdSimplex.{0}.map (eqToHom (trailingIndex_last k r v))) :=
    Functor.map_isIso _ _
  MonoidalCategory.tensor_isIso _ _

variable (hk : 1 ≤ k) (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1))

include hk hgood

/-- A family spread over trailing zeros consists of composite algebras exactly when the family
does. -/
theorem isMoritaFamily_trailingFamily_iff {v : MultiSimplex (k + 1)} {q : SimplexCategory}
    (s : NerveSection (moritaProjection v q)
      (((S.shapeAlgebras (trailingShape r)).gridDiagram k).obj j)) :
    IsMoritaFamily (S.gridDiagram (k + r)) (S.trailingFamily k r s) ↔
      IsMoritaFamily ((S.shapeAlgebras (trailingShape r)).gridDiagram k) s := by
  rw [S.isMoritaFamily_gridDiagram_iff (hk.trans le_self_add)
      (S.hasGoodEnRelativeTensorProducts_of_one hgood _),
    (S.shapeAlgebras (trailingShape r)).isMoritaFamily_gridDiagram_iff hk
      (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood _ k)]
  let ε := trailingParameters k r v q
  let A := SSet.stdSimplex.{0}.obj ((trailingIndex k r).obj v (Fin.last (k + r))) ⊗
    SSet.stdSimplex.obj q
  let B := SSet.stdSimplex.{0}.obj (v (Fin.last k)) ⊗ SSet.stdSimplex.obj q
  have hε : ∀ y, ∃ x : A _⦋0⦌, ε.app _ x = y := fun y ↦ ⟨(inv ε).app _ y,
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id ε) _) y⟩
  let at₀ (x : A _⦋0⦌) := (S.trailingFamily k r s).pullback (lift (𝟙 _) (SSet.const x))
  let at₁ (y : B _⦋0⦌) := s.pullback (lift (𝟙 _) (SSet.const y))
  have hv₀ : ∀ i l, (S.trailingFamily k r s).atVertex i l =
      at₀ (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm l) :=
    fun _ _ ↦ rfl
  have hv₁ : ∀ i l, s.atVertex i l =
      at₁ (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm l) :=
    fun _ _ ↦ rfl
  have hA : ∀ x : A _⦋0⦌, ∃ i l,
      x = (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm l) := fun x ↦
    ⟨_, _, Prod.ext (Equiv.symm_apply_apply _ x.1).symm (Equiv.symm_apply_apply _ x.2).symm⟩
  have hB : ∀ y : B _⦋0⦌, ∃ i l,
      y = (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm l) := fun x ↦
    ⟨_, _, Prod.ext (Equiv.symm_apply_apply _ x.1).symm (Equiv.symm_apply_apply _ x.2).symm⟩
  let γ := eqToHom (trailingIndex_last k r v)
  let d := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have halg : ∀ y, NerveSection.PreservesCocartesian (G := (Over.forget _).op) (at₁ y)
        (inert k) := fun y ↦ by
      obtain ⟨x, rfl⟩ := hε y
      obtain ⟨i, l, rfl⟩ := hA x
      exact (S.preservesCocartesian_spreadFamily_atPoint_iff ε s _).1 (hv₀ i l ▸ h.1 i l)
    refine ⟨fun i l ↦ hv₁ i l ▸ halg _, ?_, fun i l ↦ hv₁ i l ▸ ?_⟩
    · rintro ⟨e₁, e₂, e₃⟩ ⟨c, hc⟩ ⟨b, hb⟩
      obtain rfl : e₁ = _ := hc
      obtain rfl : e₂ = _ := hb
      let y : B _⦋1⦌ := ((SSet.stdSimplex.obj (v (Fin.last k))).map d b, e₃)
      let f : A _⦋1⦌ := (inv ε).app _ y
      have hf : ε.app _ f = y :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id ε) _) _
      have key : ∀ f₀ : B _⦋1⦌, ε.app _ f = f₀ → SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          (s.app (m := op ⦋1⦌) (((nerve (Over ((firstIndices k).obj v))ᵒᵖ).map d c, f₀) :
            (moritaDomain v q) _⦋1⦌))) := by
        rintro _ rfl
        refine S.isEquivalenceEdge_of_spreadFamily ε s fun c' ↦ h.2.1 _ ⟨c', rfl⟩ ?_
        let b₀ : B _⦋0⦌ := (b, SSet.stdSimplex.obj₀Equiv.symm 0)
        have hb₀ : (ε.app _ ((inv ε).app (op ⦋0⦌) b₀)).1 = b := congrArg Prod.fst
          (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id ε) (op ⦋0⦌)) b₀)
        refine ⟨((inv ε).app (op ⦋0⦌) b₀).1, ?_⟩
        have hγ : IsIso (SSet.stdSimplex.{0}.map γ) := Functor.map_isIso _ _
        have hinj : Function.Injective ((SSet.stdSimplex.{0}.map γ).app (op ⦋1⦌)) :=
          ((isIso_iff_bijective _).1 (NatIso.isIso_app_of_isIso (SSet.stdSimplex.{0}.map γ) _)).1
        refine hinj ((congrArg Prod.fst hf).trans ?_)
        refine Eq.trans ?_ (NatTrans.naturality_apply (SSet.stdSimplex.{0}.map γ) d _).symm
        exact congrArg ((SSet.stdSimplex.obj (v (Fin.last k))).map d) hb₀.symm
      exact key _ hf
    · obtain ⟨x, hx⟩ := hε (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm l)
      rw [← hx]
      obtain ⟨i', l', rfl⟩ := hA x
      exact (S.isCompositeAlgebra_spreadFamily_atPoint_iff ε (fun _ ↦ rfl) hk hgood
        (halg _)).1 (hv₀ i' l' ▸ h.2.2 i' l')
  · have halg : ∀ y, NerveSection.PreservesCocartesian (G := (Over.forget _).op) (at₁ y)
        (inert k) := fun y ↦ by
      obtain ⟨i, l, rfl⟩ := hB y
      exact hv₁ i l ▸ h.1 i l
    refine ⟨fun i l ↦ (hv₀ i l).symm ▸
      (S.preservesCocartesian_spreadFamily_atPoint_iff ε s _).2 (halg _), ?_, fun i l ↦ ?_⟩
    · rintro ⟨e₁, e₂, e₃⟩ ⟨c, hc⟩ ⟨b, hb⟩
      obtain rfl : e₁ = _ := hc
      obtain rfl : e₂ = _ := hb
      let f : A _⦋1⦌ := ((SSet.stdSimplex.obj _).map d b, e₃)
      have h₁ : (ε.app (op ⦋1⦌) f).1 = (SSet.stdSimplex.{0}.map γ).app (op ⦋1⦌) f.1 := rfl
      have hn := NatTrans.naturality_apply (SSet.stdSimplex.{0}.map γ) d b
      have hb' := h₁.trans hn
      exact S.isEquivalenceEdge_spreadFamily ε s (f := f) (h.2.1 _ ⟨_, rfl⟩ ⟨_, hb'⟩)
    · rw [hv₀]
      obtain ⟨i', l', e⟩ := hB (ε.app _
        (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm l))
      refine (S.isCompositeAlgebra_spreadFamily_atPoint_iff ε (fun _ ↦ rfl) hk hgood (halg _)).2 ?_
      have key : ∀ y, ε.app _ (SSet.stdSimplex.obj₀Equiv.symm i,
          SSet.stdSimplex.obj₀Equiv.symm l) = y → IsCompositeAlgebra (at₁ y) →
          IsCompositeAlgebra (at₁ (ε.app _ (SSet.stdSimplex.obj₀Equiv.symm i,
            SSet.stdSimplex.obj₀Equiv.symm l))) := by
        rintro y rfl hy
        exact hy
      exact key _ e (hv₁ i' l' ▸ h.2.2 i' l')

/-- Spreading over trailing zeros, on the spaces of composite algebras. -/
noncomputable def trailingSpread :
    (S.shapeAlgebras (trailingShape r)).moritaGamma k ⟶
      (𝟭 SegalGamma).prod (trailingIndex k r).op ⋙ S.moritaGamma (k + r) where
  app _ :=
    { app := fun _ ↦ ↾fun s ↦ ⟨S.trailingFamily k r s.1,
        (S.isMoritaFamily_trailingFamily_iff k r hk hgood s.1).2 s.2⟩
      naturality := fun q q' h ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (by
        refine ((S.trailingFamily_transport k r (𝟙 _) (𝟙 _) h.unop s.1).symm.trans ?_)
        exact congrArg (fun g ↦ (S.trailingFamily k r s.1).transport _ g h.unop)
          ((trailingIndex k r).map_id _)) }
  naturality _ _ g := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (S.trailingFamily_transport k r g.1 g.2.unop (𝟙 _) s.1).symm)

/-- Spreading over trailing zeros is bijective. -/
theorem bijective_trailingSpread (p : SegalGamma × (MultiSimplex (k + 1))ᵒᵖ)
    (q : SimplexCategoryᵒᵖ) :
    Function.Bijective (((S.trailingSpread k r hk hgood).app p).app q) := by
  refine ⟨fun s s' h ↦ Subtype.ext (S.spreadFamily_injective _ (congrArg Subtype.val h)),
    fun T ↦ ?_⟩
  let ε := trailingParameters k r p.2.unop q.unop
  obtain ⟨s, hs⟩ := S.exists_spreadFamily_eq ε
    (ea := trailingIndex_outer_obj k r p.2.unop)
    (ez := trailingIndex_inner k r p.2.unop) T.1 fun x ↦ by
      obtain ⟨i, l, rfl⟩ : ∃ i l, x =
          (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm l) :=
        ⟨_, _, Prod.ext (Equiv.symm_apply_apply _ x.1).symm (Equiv.symm_apply_apply _ x.2).symm⟩
      exact T.2.1 i l
  refine ⟨⟨s, (S.isMoritaFamily_trailingFamily_iff k r hk hgood s).1 ?_⟩, Subtype.ext hs⟩
  exact Eq.mpr (congrArg (IsMoritaFamily _) hs) T.2

/-- **The trailing link**: at trailing zeros the Morita category is that of the algebras of the
trailing shape, naturally in the finite pointed set and the indices. -/
noncomputable def trailingLink :
    (S.shapeAlgebras (trailingShape r)).moritaGamma k ≅
      (𝟭 SegalGamma).prod (trailingIndex k r).op ⋙ S.moritaGamma (k + r) :=
  have : ∀ p, IsIso ((S.trailingSpread k r hk hgood).app p) := fun p ↦
    have : ∀ q, IsIso (((S.trailingSpread k r hk hgood).app p).app q) := fun q ↦
      (isIso_iff_bijective _).2 (S.bijective_trailingSpread k r hk hgood p q)
    NatIso.isIso_of_isIso_app _
  have : IsIso (S.trailingSpread k r hk hgood) := NatIso.isIso_of_isIso_app _
  asIso (S.trailingSpread k r hk hgood)

end SymmetricMonoidalQuasicategory

end Canon
