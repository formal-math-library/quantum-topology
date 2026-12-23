import Canon.CobordismGeneral.Algebras.Proofs.AdjunctionCell
import Canon.CobordismGeneral.Algebras.Proofs.NamedReflection
import Canon.CobordismGeneral.Algebras.Proofs.Nerve

/-!
# Adjoints in the nerve of a simplicial category

The bisimplicial space of 1- and 2-morphisms of the nerve of a simplicial category is the
levelwise classification diagram.  A fully faithful map of simplicial categories reflects the
adjunction cells of six morphisms of chains, up to isomorphism of the chain.  So the nerve admits
adjoints for 1-morphisms when every 1-morphism is, up to isomorphism, either middle edge of such
a cell.

## Main definitions and results

* `CobordismGeneral.Algebras.doubleNerveCellsIso G`
* `CobordismGeneral.Algebras.isAdjunctionCell_of_fullyFaithful`
* `CobordismGeneral.Algebras.exists_isAdjunctionCell_of_isAdjointPair`
* `CobordismGeneral.Algebras.admitsAdjoints_doubleNerve`
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismGeneral.Algebras

variable {G G' : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}}

section Points

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Isomorphic objects give points in one component of the classification diagram. -/
theorem π₀_mk_isoNervePoint_eq {a b : C} (e : a ≅ b) :
    SSet.π₀.mk (isoNervePoint a) = SSet.π₀.mk (isoNervePoint b) :=
  SSet.π₀.sound (nerve.edgeMk (C := Core (ComposableArrows C 0))
    (x := Core.mk (ComposableArrows.mk₀ a)) (y := Core.mk (ComposableArrows.mk₀ b))
    ⟨ComposableArrows.isoMk₀ e⟩)

/-- A fully faithful functor reflects the arrows of classification diagrams and their
composites. -/
theorem reflectsArrows_isoNerveMap (F : C ⥤ D) [F.Full] [F.Faithful] :
    ReflectsArrows (isoNerveMap F) where
  bijective x y := by
    obtain ⟨a, rfl⟩ : ∃ a, isoNervePoint a = x := ⟨_, isoNervePoint_isoNerveObj x⟩
    obtain ⟨b, rfl⟩ : ∃ b, isoNervePoint b = y := ⟨_, isoNervePoint_isoNerveObj y⟩
    refine ⟨fun c c' h => ?_, fun c => ?_⟩
    · obtain ⟨f, hf⟩ := exists_isoNerveArrow_of_src_tgt
        (⟨_, _, c⟩ : HoArrow (isoNerve C)) (a := a) (b := b) rfl rfl
      obtain ⟨g, hg⟩ := exists_isoNerveArrow_of_src_tgt
        (⟨_, _, c'⟩ : HoArrow (isoNerve C)) (a := a) (b := b) rfl rfl
      have e : HoArrow.map (isoNerveMap F) ⟨_, _, c⟩ = HoArrow.map (isoNerveMap F) ⟨_, _, c'⟩ :=
        Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq h)))
      rw [hf, hg, map_isoNerveMap_isoNerveArrow, map_isoNerveMap_isoNerveArrow] at e
      obtain rfl := F.map_injective (isoNerveArrow_injective e)
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (hf.trans hg.symm)).2)).2
    · obtain ⟨f, hf⟩ := exists_isoNerveArrow_of_src_tgt
        (⟨_, _, c⟩ : HoArrow (isoNerve D)) (a := F.obj a) (b := F.obj b)
        (isoNerveMap_app_isoNervePoint F a) (isoNerveMap_app_isoNervePoint F b)
      obtain ⟨g, rfl⟩ := F.map_surjective f
      rw [← map_isoNerveMap_isoNerveArrow] at hf
      generalize hu : isoNerveArrow g = u at hf
      obtain ⟨x', y', c'⟩ := u
      obtain rfl : isoNervePoint a = x' := (isoNerveArrow_src g).symm.trans (congrArg (·.src) hu)
      obtain rfl : isoNervePoint b = y' := (isoNerveArrow_tgt g).symm.trans (congrArg (·.tgt) hu)
      exact ⟨c', (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hf).2)).2).symm⟩
  isComposite {u v w} h₁ h₂ h₃ h := by
    obtain ⟨a, b, f, rfl⟩ := exists_isoNerveArrow_eq u
    obtain ⟨b', c, g, rfl⟩ := exists_isoNerveArrow_eq v
    obtain rfl := isoNervePoint_injective
      ((isoNerveArrow_tgt f).symm.trans (h₁.trans (isoNerveArrow_src g)))
    obtain ⟨e, rfl⟩ := exists_isoNerveArrow_of_src_tgt w
      (h₂.trans (isoNerveArrow_src f)) (h₃.trans (isoNerveArrow_tgt g))
    simp only [map_isoNerveMap_isoNerveArrow, isComposite_isoNerveArrow_iff] at h ⊢
    rw [← F.map_comp] at h
    rw [F.map_injective (isoNerveArrow_injective h)]

end Points

variable (G) in
/-- The 1- and 2-morphisms of the nerve of a simplicial category are the classification diagrams
of its levels. -/
def doubleNerveCellsIso : (doubleNerve G).cells 1 ≅ levelNerves G :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} θ => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (isoNerveMap (G.map (𝟙 a)).toFunctor).app b ≫ (isoNerve (G.obj a)).map θ =
        (isoNerve (G.obj a)).map θ
      rw [G.map_id]
      exact Category.id_comp _)
    fun {a a'} θ => NatTrans.ext (funext fun b => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (isoNerveMap (G.map θ).toFunctor).app b ≫ (isoNerve (G.obj a')).map (𝟙 b) =
        (isoNerveMap (G.map θ).toFunctor).app b
      rw [(isoNerve (G.obj a')).map_id]
      exact Category.comp_id _)

/-- The levels of the levelwise classification diagram are Kan complexes. -/
theorem kanComplex_levelNerves_obj (G : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}) (a b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((levelNerves G).obj a).obj b) :=
  kanComplex_isoNerve_obj _ b

/-- **A fully faithful map reflects adjunction cells of chains, up to isomorphism.** -/
theorem isAdjunctionCell_of_fullyFaithful (τ : G ⟶ G')
    (hfull : ∀ p, (τ.app p).toFunctor.Full) (hfaith : ∀ p, (τ.app p).toFunctor.Faithful)
    {W : G.obj (op ⦋4⦌)} {W' : G'.obj (op ⦋4⦌)}
    (hW' : AdmitsAdjoints.IsAdjunctionCell (levelNerves G') (isoNervePoint W'))
    (e : (τ.app (op ⦋4⦌)).toFunctor.obj W ≅ W') :
    AdmitsAdjoints.IsAdjunctionCell (levelNerves G) (isoNervePoint W) := by
  have h : AdmitsAdjoints.IsAdjunctionCell (levelNerves G')
      ((((Functor.whiskerRight τ isoNerveFunctor).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (isoNervePoint W)) := by
    refine isAdjunctionCell_of_π₀_eq (kanComplex_levelNerves_obj G') ?_ hW'
    exact (π₀_mk_isoNervePoint_eq e.symm).trans
      (congrArg SSet.π₀.mk (isoNerveMap_app_isoNervePoint _ W).symm)
  obtain ⟨η', ε', h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf _).1 h
  have r : ∀ p, ReflectsArrows ((Functor.whiskerRight τ isoNerveFunctor).app p) := fun p => by
    have := hfull p
    have := hfaith p
    exact reflectsArrows_isoNerveMap _
  obtain ⟨η, ε, h', -, -⟩ := exists_unitCounitCellOf_of_map _ (r _) (r _) h
  exact (unitCounitCell_iff_exists_unitCounitCellOf _).2 ⟨η, ε, h'⟩

/-- An invertible arrow between two points of a classification diagram is an isomorphism. -/
theorem nonempty_iso_of_isIso {C : Type u} [Category.{v} C] {a b : C} {e : HoArrow (isoNerve C)}
    (he : e.IsIso) (hs : e.src = isoNervePoint a) (ht : e.tgt = isoNervePoint b) :
    Nonempty (a ≅ b) := by
  obtain ⟨f, rfl⟩ := exists_isoNerveArrow_of_src_tgt e hs ht
  exact ⟨@asIso _ _ _ _ f ((isIso_isoNerveArrow_iff f).1 he)⟩

/-- An adjunction cell of chains identifies its first two and its last two 1-morphisms. -/
theorem nonempty_iso_of_isAdjunctionCell {W : G.obj (op ⦋4⦌)}
    (h : AdmitsAdjoints.IsAdjunctionCell (levelNerves G) (isoNervePoint W)) :
    Nonempty (chainTriangle G W 0 1 2 ≅ chainTriangle G W 2 3 4) := by
  obtain ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hs, ht, hT, hT', -⟩ := h
  exact nonempty_iso_of_isIso (C := G.obj (op ⦋2⦌)) ⟨⟨T', hT⟩, ⟨T', hT'⟩⟩
    (hs.trans (map_isoNervePoint _ W)) (ht.trans (map_isoNervePoint _ W))

/-- Being an adjoint pair passes along isomorphisms of the two 1-morphisms. -/
theorem isAdjointPair_congr {l r l' r' : G.obj (op ⦋1⦌)}
    (h : AdmitsAdjoints.IsAdjointPair (levelNerves G) (isoNervePoint l) (isoNervePoint r))
    (el : l' ≅ l) (er : r' ≅ r) :
    AdmitsAdjoints.IsAdjointPair (levelNerves G) (isoNervePoint l') (isoNervePoint r') := by
  obtain ⟨ω, hω, ⟨a, ha, hls, hlt⟩, b, hb, hrs, hrt⟩ := h
  obtain ⟨W, rfl⟩ : ∃ W, isoNervePoint (C := G.obj (op ⦋4⦌)) W = ω :=
    ⟨_, isoNervePoint_isoNerveObj ω⟩
  obtain ⟨ea⟩ := nonempty_iso_of_isIso (C := G.obj (op ⦋1⦌)) ha hls
    (hlt.trans (map_isoNervePoint _ W))
  obtain ⟨eb⟩ := nonempty_iso_of_isIso (C := G.obj (op ⦋1⦌)) hb hrs
    (hrt.trans (map_isoNervePoint _ W))
  exact ⟨_, hω,
    ⟨isoNerveArrow (el ≪≫ ea).hom, (isIso_isoNerveArrow_iff _).2 inferInstance,
      isoNerveArrow_src _, (isoNerveArrow_tgt _).trans (map_isoNervePoint _ W).symm⟩,
    ⟨isoNerveArrow (er ≪≫ eb).hom, (isIso_isoNerveArrow_iff _).2 inferInstance,
      isoNerveArrow_src _, (isoNerveArrow_tgt _).trans (map_isoNervePoint _ W).symm⟩⟩

/-- The edge of a chain over one isomorphic to a chain is isomorphic to the edge of the latter. -/
def chainEdgeIso (τ : G ⟶ G') {n : ℕ} {W : G.obj (op ⦋n⦌)} {W' : G'.obj (op ⦋n⦌)}
    (e : (τ.app (op ⦋n⦌)).toFunctor.obj W ≅ W') (a b : Fin (n + 1)) :
    (τ.app (op ⦋1⦌)).toFunctor.obj (chainEdge G W a b) ≅ chainEdge G' W' a b :=
  eqToIso (congrArg (fun F : G.obj (op ⦋n⦌) ⟶ G'.obj (op ⦋1⦌) => F.toFunctor.obj W)
    (τ.naturality (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op)) ≪≫
    (chainPull G' _).mapIso e

/-- An adjoint pair downstairs of the images of two 1-morphisms comes from an adjunction cell
upstairs on 1-morphisms isomorphic to these. -/
theorem exists_isAdjunctionCell_of_isAdjointPair (τ : G ⟶ G')
    (hfull : ∀ p, (τ.app p).toFunctor.Full) (hfaith : ∀ p, (τ.app p).toFunctor.Faithful)
    (hsurj : (τ.app (op ⦋4⦌)).toFunctor.EssSurj) {l r : G.obj (op ⦋1⦌)}
    (h : AdmitsAdjoints.IsAdjointPair (levelNerves G')
      (isoNervePoint ((τ.app (op ⦋1⦌)).toFunctor.obj l))
      (isoNervePoint ((τ.app (op ⦋1⦌)).toFunctor.obj r))) :
    ∃ W, AdmitsAdjoints.IsAdjunctionCell (levelNerves G) (isoNervePoint W) ∧
      Nonempty (l ≅ chainEdge G W 1 2) ∧ Nonempty (r ≅ chainEdge G W 2 3) := by
  obtain ⟨ω, hω, ⟨el, hel, hls, hlt⟩, er, her, hrs, hrt⟩ := h
  obtain ⟨W', rfl⟩ : ∃ W', isoNervePoint (C := G'.obj (op ⦋4⦌)) W' = ω :=
    ⟨_, isoNervePoint_isoNerveObj ω⟩
  obtain ⟨a⟩ := nonempty_iso_of_isIso (C := G'.obj (op ⦋1⦌)) hel hls
    (hlt.trans (map_isoNervePoint _ W'))
  obtain ⟨b⟩ := nonempty_iso_of_isIso (C := G'.obj (op ⦋1⦌)) her hrs
    (hrt.trans (map_isoNervePoint _ W'))
  let e := (τ.app (op ⦋4⦌)).toFunctor.objObjPreimageIso W'
  have := hfull (op ⦋1⦌)
  have := hfaith (op ⦋1⦌)
  exact ⟨_, isAdjunctionCell_of_fullyFaithful τ hfull hfaith hω e,
    ⟨(τ.app (op ⦋1⦌)).toFunctor.preimageIso (a ≪≫ (chainEdgeIso τ e 1 2).symm)⟩,
    ⟨(τ.app (op ⦋1⦌)).toFunctor.preimageIso (b ≪≫ (chainEdgeIso τ e 2 3).symm)⟩⟩

/-- The nerve of a simplicial category admits adjoints for 1-morphisms when every 1-morphism is
isomorphic to the edge from `1` to `2` of one adjunction cell and to the edge from `2` to `3` of
another. -/
theorem admitsAdjoints_doubleNerve
    (h : ∀ E : G.obj (op ⦋1⦌),
      (∃ W, AdmitsAdjoints.IsAdjunctionCell (levelNerves G) (isoNervePoint W) ∧
        Nonempty (E ≅ chainEdge G W 1 2)) ∧
      ∃ W, AdmitsAdjoints.IsAdjunctionCell (levelNerves G) (isoNervePoint W) ∧
        Nonempty (E ≅ chainEdge G W 2 3)) :
    AdmitsAdjoints 1 (doubleNerve G) := by
  intro f
  have hK : SSet.KanComplex ((((doubleNerve G).cells 1) _⦋1⦌) _⦋0⦌) :=
    kanComplex_doubleNerve_obj G _
  refine HasAdjointCells.exists_isAdjointPair ?_
  let E := isoNerveObj (C := G.obj (op ⦋1⦌))
    ((((doubleNerveCellsIso G).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
  have key : HasAdjointCells (levelNerves G)
      ((((doubleNerveCellsIso G).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f) := by
    rw [← isoNervePoint_isoNerveObj (C := G.obj (op ⦋1⦌))
      ((((doubleNerveCellsIso G).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)]
    refine ⟨?_, ?_⟩
    · obtain ⟨W, hW, ⟨e⟩⟩ := (h E).1
      exact ⟨_, hW, (congrArg SSet.π₀.mk (map_isoNervePoint _ W)).trans
        (π₀_mk_isoNervePoint_eq e.symm)⟩
    · obtain ⟨W, hW, ⟨e⟩⟩ := (h E).2
      exact ⟨_, hW, (congrArg SSet.π₀.mk (map_isoNervePoint _ W)).trans
        (π₀_mk_isoNervePoint_eq e.symm)⟩
  exact key.map (doubleNerveCellsIso G).inv

end CobordismGeneral.Algebras
