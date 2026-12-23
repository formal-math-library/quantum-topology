import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamily
import Canon.Lemmas.InfinityCat.IsomorphicSections

/-!
# Sections with the same homology at flat roots

A coCartesian section of the modules along a diagram of algebras, discrete at flat roots, is
determined by its homology in degree zero: sections with naturally isomorphic homology are
isomorphic, so the diagrams of modules they give are naturally equivalent over the diagram.  The
homology may be read on semifree pairs and maps of pairs that give the vertices and the edges of a
section.

## Main results

* `DerivedGeometry.FlatRoots.vertexIso_of_homologyEquiv`;
* `DerivedGeometry.FlatRoots.areNaturallyEquivalentOver_of_homologyEquiv`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.MappingFamily (family toBase toFamily toFamily_comp isPullback_toFamily_toBase
  range_lift_le_family)

noncomputable section

namespace DerivedGeometry

/-- A transformation to a diagram of arrows is one to any diagram with the same arrows. -/
theorem exists_natural_of_mk₁_eq {I C : Type (u + 1)} [SmallCategory I] [SmallCategory C]
    {G : I ⥤ C} {A B : I → C} {p : ∀ {a b : I}, (a ⟶ b) → (A a ⟶ A b)}
    {q : ∀ {a b : I}, (a ⟶ b) → (B a ⟶ B b)}
    (h : ∀ {a b : I} (θ : a ⟶ b), ComposableArrows.mk₁ (p θ) = ComposableArrows.mk₁ (q θ))
    (i : ∀ a, G.obj a ≅ A a)
    (hi : ∀ {a b : I} (θ : a ⟶ b), G.map θ ≫ (i b).hom = (i a).hom ≫ p θ) :
    ∃ j : ∀ a, G.obj a ≅ B a, ∀ {a b : I} (θ : a ⟶ b), G.map θ ≫ (j b).hom = (j a).hom ≫ q θ := by
  obtain rfl : A = B :=
    funext fun a => congrArg (fun c : ComposableArrows C 1 => c.obj 0) (h (𝟙 a))
  refine ⟨i, fun {a b} θ => ?_⟩
  have e : p θ = q θ := Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective (h θ))
  rw [← e, hi]

variable {k : Type u} [CommRing k] {I : Type (u + 1)} [SmallCategory I] {r : I ⥤ CommAlgCat.{u} k}

/-- Natural isomorphisms of the sections of two systems give an isomorphism of the systems. -/
theorem nonempty_iso_of_sectionFunctor {M N : BaseChangeSystem r}
    (w : M.sectionFunctor ≅ N.sectionFunctor) : Nonempty (M ≅ N) := by
  -- the arrows of indices are a natural automorphism, which the transitions undo
  let c : ∀ a : I, a ⟶ a := fun a => (w.inv.app a).base
  have hc : ∀ {a b : I} (θ : a ⟶ b), θ ≫ c b = c a ≫ θ := fun θ =>
    congrArg IndexedModule.Hom.base (w.inv.naturality θ)
  let u : N.sectionFunctor ≅ N.sectionFunctor := NatIso.ofComponents
    (fun a => N.sectionFunctor.mapIso
      ((IndexedModule.proj r).mapIso ((w.app a).symm)))
    (fun {a b} θ => (N.sectionFunctor.map_comp θ (c b)).symm.trans
      ((congrArg N.sectionFunctor.map (hc θ)).trans (N.sectionFunctor.map_comp (c a) θ)))
  let v : M.sectionFunctor ≅ N.sectionFunctor := w ≪≫ u
  have hv : ∀ a, (v.hom.app a).base = 𝟙 a := fun a =>
    congrArg IndexedModule.Hom.base (w.app a).hom_inv_id
  have hv' : ∀ a, (v.inv.app a).base = 𝟙 a := fun a => by
    have h := congrArg IndexedModule.Hom.base (v.inv_hom_id_app a)
    change (v.inv.app a).base ≫ (v.hom.app a).base = 𝟙 a at h
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (hv a)).symm.trans h)
  exact ⟨(IndexedModule.ofSystem r).preimageIso (ObjectProperty.isoMk _
    { hom := ⟨v.hom, hv⟩
      inv := ⟨v.inv, hv'⟩
      hom_inv_id := SectionCat.Hom.ext v.hom_inv_id
      inv_hom_id := SectionCat.Hom.ext v.inv_hom_id })⟩

/-- Natural isomorphisms through given diagrams of indexed modules give an isomorphism of the
systems. -/
theorem nonempty_iso_of_natural {M N : BaseChangeSystem r} {P P' : I → IndexedModule r}
    {p : ∀ {a b : I}, (a ⟶ b) → (P a ⟶ P b)} {p' : ∀ {a b : I}, (a ⟶ b) → (P' a ⟶ P' b)}
    (i : ∀ a, ((IndexedModule.ofSystem r).obj M).obj.toFunctor.obj a ≅ P a)
    (hi : ∀ {a b : I} (θ : a ⟶ b), ((IndexedModule.ofSystem r).obj M).obj.toFunctor.map θ ≫
      (i b).hom = (i a).hom ≫ p θ)
    (i' : ∀ a, ((IndexedModule.ofSystem r).obj N).obj.toFunctor.obj a ≅ P' a)
    (hi' : ∀ {a b : I} (θ : a ⟶ b), ((IndexedModule.ofSystem r).obj N).obj.toFunctor.map θ ≫
      (i' b).hom = (i' a).hom ≫ p' θ)
    (w : ∀ a, P a ≅ P' a) (hw : ∀ {a b : I} (θ : a ⟶ b), p θ ≫ (w b).hom = (w a).hom ≫ p' θ) :
    Nonempty (M ≅ N) :=
  nonempty_iso_of_sectionFunctor (NatIso.ofComponents (fun a => i a ≪≫ w a ≪≫ (i' a).symm)
    fun {a b} θ => by
      change ((IndexedModule.ofSystem r).obj M).obj.toFunctor.map θ ≫
          ((i b).hom ≫ (w b).hom ≫ (i' b).inv) =
        ((i a).hom ≫ (w a).hom ≫ (i' a).inv) ≫
          ((IndexedModule.ofSystem r).obj N).obj.toFunctor.map θ
      rw [reassoc_of% (hi θ), reassoc_of% (hw θ)]
      simp only [Category.assoc]
      congr 2
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hi' θ, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])

variable {g : nerve I ⟶ DGAlgebra k} (D : DiagramRings g r)

namespace DiagramRings

section Index

variable {a : I} {X X' : SemifreePair k}
  (hX : X.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
  (hX' : X'.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))

/-- A map of the homology of two pairs over the algebra at an index that is linear over the ring
there, as a map of indexed modules. -/
def objAtMap (γ : X.module.toDGModule.homology 0 →+ X'.module.toDGModule.homology 0)
    (hγ : ∀ (c : r.obj a) m, γ ((D.isoAt hX).hom.hom c • m) = (D.isoAt hX').hom.hom c • γ m) :
    D.objAt X hX ⟶ D.objAt X' hX' :=
  ⟨𝟙 a, ⟨(D.isoAt hX).inv ≫ (D.isoAt hX').hom, γ, fun c m => by
    obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso (D.isoAt hX).hom).2 c
    exact (hγ c m).trans (congrArg (fun c => (D.isoAt hX').hom.hom c • γ m)
      (ConcreteCategory.congr_hom (D.isoAt hX).hom_inv_id c).symm)⟩, by simp⟩

/-- A bijection of the homology of two pairs over the algebra at an index that is linear over the
ring there, as an isomorphism of indexed modules. -/
def objAtIso (γ : X.module.toDGModule.homology 0 ≃+ X'.module.toDGModule.homology 0)
    (hγ : ∀ (c : r.obj a) m, γ ((D.isoAt hX).hom.hom c • m) = (D.isoAt hX').hom.hom c • γ m) :
    D.objAt X hX ≅ D.objAt X' hX' where
  hom := D.objAtMap hX hX' γ hγ
  inv := D.objAtMap hX' hX γ.symm fun c m => γ.injective <| (γ.apply_symm_apply _).trans
    ((congrArg _ (γ.apply_symm_apply m).symm).trans (hγ c (γ.symm m)).symm)
  hom_inv_id := IndexedModule.hom_ext (Category.comp_id _) γ.symm_apply_apply
  inv_hom_id := IndexedModule.hom_ext (Category.comp_id _) γ.apply_symm_apply

end Index

/-- The maps of pairs that give the edges of a diagram of single modules lie over those that give
the edges of its diagram of algebras. -/
theorem algebraEdge_of_edge {s : nerve I ⟶ (singleModules k : SSet.{u + 1})}
    (hs : s ≫ singleModulesProj k = g) {a b : I} {θ : a ⟶ b} {X Y : SemifreePair k} {f : X ⟶ Y}
    (hf : SemifreePair.edge f = (s.app (op ⦋1⦌) (ComposableArrows.mk₁ θ)).1) :
    (algebraEdge (SemifreePair.algMap f)).edge = g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ) :=
  (SemifreePair.toAlgebra_edge f).symm.trans ((congrArg _ hf).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌)) (ComposableArrows.mk₁ θ)))

end DiagramRings

/-- The homology of a coCartesian section, through maps of pairs that give its edges. -/
theorem exists_natural_objAt {x : (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}) _⦋0⦌}
    {X : I → SemifreePair k}
    (hX : ∀ a, (X a).alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    {f : ∀ {a b : I}, (a ⟶ b) → (X a ⟶ X b)}
    (hf : ∀ {a b : I} (θ : a ⟶ b), SemifreePair.edge (f θ) =
      ((sectionMap x ≫ toFamily (singleModulesProj k) g).app (op ⦋1⦌) (ComposableArrows.mk₁ θ)).1)
    (h : ∀ {a b : I} (θ : a ⟶ b), (algebraEdge (SemifreePair.algMap (f θ))).edge =
      g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ))
    {G : I ⥤ IndexedModule r}
    (i : ∀ a, G.obj a ≅ D.homologyObj ((sectionMap x).app _ (indexVertex a)))
    (hi : ∀ {a b : I} (θ : a ⟶ b), G.map θ ≫ (i b).hom =
      (i a).hom ≫ D.homologyHom ((nerve.edgeMk θ).map (sectionMap x))) :
    ∃ j : ∀ a, G.obj a ≅ D.objAt (X a) (hX a), ∀ {a b : I} (θ : a ⟶ b),
      G.map θ ≫ (j b).hom = (j a).hom ≫ D.homAt θ (f θ) (hX a) (hX b) (h θ) := by
  refine exists_natural_of_mk₁_eq
    (A := fun a => D.homologyObj ((sectionMap x).app _ (indexVertex a)))
    (B := fun a => D.objAt (X a) (hX a))
    (p := fun {_ _} θ => D.homologyHom ((nerve.edgeMk θ).map (sectionMap x)))
    (q := fun {a b} θ => D.homAt θ (f θ) (hX a) (hX b) (h θ)) (fun {a b} θ => ?_) i hi
  have h₁ : (toBase (singleModulesProj k) g).app (op ⦋1⦌)
      ((nerve.edgeMk θ).map (sectionMap x)).edge = ComposableArrows.mk₁ θ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sectionMap_comp (M := nerveMap (𝟭 I)) rfl x)
      (op ⦋1⦌)) (ComposableArrows.mk₁ θ)
  have h₂ : SemifreePair.edge (f θ) = ((toFamily (singleModulesProj k) g).app (op ⦋1⦌)
      ((nerve.edgeMk θ).map (sectionMap x)).edge).1 := hf θ
  exact D.mk₁_homologyHom ((nerve.edgeMk θ).map (sectionMap x)) θ h₁ (f θ) h₂ (hX a) (hX b) (h θ)

/-- Where the pairs that give the edges of a section have homology in degree zero alone, so has
the section. -/
theorem isDiscreteModule_of_edge {x : (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}) _⦋0⦌}
    {a : I} {X Y : SemifreePair k} {f : X ⟶ Y}
    (hf : SemifreePair.edge f = ((sectionMap x ≫ toFamily (singleModulesProj k) g).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 a))).1)
    (hd : ∀ q : ℤ, q ≠ 0 → X.module.toDGModule.HomologyVanishes q) :
    IsDiscreteModule ((coCartesianSectionsEval (toBase (singleModulesProj k) g) _
      (indexVertex a)).app _ x) := by
  have h : SemifreePair.ofVertex ((toFamily (singleModulesProj k) g).app _
      ((sectionMap x).app _ (indexVertex a))) = X :=
    congrArg (fun e : Arrow (SemifreePair k) => e.left) (SemifreePair.arrowMk_edgeMap
      (((nerve.edgeMk (𝟙 a)).map (sectionMap x)).map (toFamily (singleModulesProj k) g)) f hf)
  rw [← sectionMap_app_zero]
  intro q hq
  rw [h]
  exact hd q hq

variable {Roots : Set I}

/-- **Sections with the same homology in degree zero, discrete at flat roots, are isomorphic.** -/
theorem FlatRoots.vertexIso_of_homologyEquiv [Algebra ℚ k] (hR : FlatRoots g Roots)
    {x x' : (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}) _⦋0⦌}
    {X X' : I → SemifreePair k}
    (hX : ∀ a, (X a).alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    (hX' : ∀ a, (X' a).alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    {f : ∀ {a b : I}, (a ⟶ b) → (X a ⟶ X b)} {f' : ∀ {a b : I}, (a ⟶ b) → (X' a ⟶ X' b)}
    (hf : ∀ {a b : I} (θ : a ⟶ b), SemifreePair.edge (f θ) =
      ((sectionMap x ≫ toFamily (singleModulesProj k) g).app (op ⦋1⦌) (ComposableArrows.mk₁ θ)).1)
    (hf' : ∀ {a b : I} (θ : a ⟶ b), SemifreePair.edge (f' θ) =
      ((sectionMap x' ≫ toFamily (singleModulesProj k) g).app (op ⦋1⦌) (ComposableArrows.mk₁ θ)).1)
    (hd : ∀ a ∈ Roots, ∀ q : ℤ, q ≠ 0 → (X a).module.toDGModule.HomologyVanishes q)
    (hd' : ∀ a ∈ Roots, ∀ q : ℤ, q ≠ 0 → (X' a).module.toDGModule.HomologyVanishes q)
    (γ : ∀ a, (X a).module.toDGModule.homology 0 ≃+ (X' a).module.toDGModule.homology 0)
    (hγs : ∀ a (c : r.obj a) m,
      γ a ((D.isoAt (hX a)).hom.hom c • m) = (D.isoAt (hX' a)).hom.hom c • γ a m)
    (hγ : ∀ {a b : I} (θ : a ⟶ b) m, γ b ((SemifreePair.ringHomologyMap (f θ)).map m) =
      (SemifreePair.ringHomologyMap (f' θ)).map (γ a m)) :
    (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}).VertexIso x x' := by
  obtain ⟨K, hK, hKv⟩ := hR.exists_isEquivalence_baseChangeSystem D
  let z : ∀ {x}, _ → _ := fun {x} hx => (⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩ :
    (InfinityCat.fullSubcomplex (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1})
      {s | ∀ a ∈ Roots, IsDiscreteModule ((coCartesianSectionsEval
        (toBase (singleModulesProj k) g) _ (indexVertex a)).app _ s)} : SSet.{u + 1}) _⦋0⦌)
  let y := z fun a ha => isDiscreteModule_of_edge (hf (𝟙 a)) (hd a ha)
  let y' := z fun a ha => isDiscreteModule_of_edge (hf' (𝟙 a)) (hd' a ha)
  have hp : ∀ x : (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}) _⦋0⦌,
      (sectionMap x ≫ toFamily (singleModulesProj k) g) ≫ singleModulesProj k = g := fun x => by
    rw [Category.assoc, toFamily_comp, ← Category.assoc, sectionMap_comp (M := nerveMap (𝟭 I)) rfl]
    rfl
  obtain ⟨i, hi⟩ := hKv y
  obtain ⟨i', hi'⟩ := hKv y'
  obtain ⟨j, hj⟩ := exists_natural_objAt D hX hf
    (fun θ => DiagramRings.algebraEdge_of_edge (hp x) (hf θ)) i hi
  obtain ⟨j', hj'⟩ := exists_natural_objAt D hX' hf'
    (fun θ => DiagramRings.algebraEdge_of_edge (hp x') (hf' θ)) i' hi'
  obtain ⟨l⟩ := nonempty_iso_of_natural j hj j' hj'
    (fun a => D.objAtIso (hX a) (hX' a) (γ a) (hγs a)) fun θ =>
      IndexedModule.hom_ext ((Category.comp_id θ).trans (Category.id_comp θ).symm) (hγ θ)
  have := isEquivalence_hoFunctor_map hK
  obtain ⟨l'⟩ := vertexIso_nerve_of_iso l
  let L := eqToIso (congrArg (hoFunctor.obj.equiv _).symm
      (nerveEquiv.symm_apply_apply (K.app _ y))).symm ≪≫ l' ≪≫
    eqToIso (congrArg (hoFunctor.obj.equiv _).symm (nerveEquiv.symm_apply_apply (K.app _ y')))
  exact nonempty_hoIso_map (InfinityCat.fullSubcomplex _ _).ι (a := y) (b := y')
    ⟨(hoFunctor.map K).toFunctor.preimageIso L⟩

/-- A coCartesian diagram of modules along `g` is that of a coCartesian section over the
indices. -/
theorem exists_sectionMap_toFamily {s : nerve I ⟶ moduleFamily k}
    (hs : s ≫ moduleFamilyProj k = lift g (SSet.const (NFin.pt.{u + 1} 1)))
    (hc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (s.app (op ⦋1⦌) e)) :
    ∃ x : (coCartesianSections (toBase (singleModulesProj k) g)
      (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}) _⦋0⦌,
      (sectionMap x ≫ toFamily (singleModulesProj k) g) ≫ (singleModules k).ι = s := by
  let s₁ : nerve I ⟶ (singleModules k : SSet.{u + 1}) :=
    Subcomplex.lift s (range_le_fibre _ _ _ (by simpa [moduleFamilyProj] using hs =≫ snd _ _))
  have hs₁ : s₁ ≫ singleModulesProj k = 𝟙 _ ≫ g := by
    rw [Subcomplex.lift_ι_assoc]
    simpa [moduleFamilyProj] using hs =≫ fst _ _
  obtain ⟨x, hx⟩ := exists_sectionMap (q := toBase (singleModulesProj k) g) (M := nerveMap (𝟭 I))
    rfl (Subcomplex.lift (lift s₁ (𝟙 _)) (range_lift_le_family _ _ hs₁))
    rfl fun e => IsCoCartesianEdge.of_isPullback (isPullback_toFamily_toBase _ g)
      (IsCoCartesianEdge.of_isPullback (isPullback_moduleOneProj (k := k)) (hc e))
  exact ⟨x, hx ▸ rfl⟩

/-- **CoCartesian diagrams of modules along `g` with the same homology in degree zero, discrete at
flat roots, are naturally equivalent.** -/
theorem FlatRoots.areNaturallyEquivalentOver_of_homologyEquiv [Algebra ℚ k]
    (hR : FlatRoots g Roots) {s s' : nerve I ⟶ moduleFamily k}
    (hs : s ≫ moduleFamilyProj k = lift g (SSet.const (NFin.pt.{u + 1} 1)))
    (hs' : s' ≫ moduleFamilyProj k = lift g (SSet.const (NFin.pt.{u + 1} 1)))
    (hc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (s.app (op ⦋1⦌) e))
    (hc' : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (s'.app (op ⦋1⦌) e))
    {X X' : I → SemifreePair k}
    (hX : ∀ a, (X a).alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    (hX' : ∀ a, (X' a).alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    {f : ∀ {a b : I}, (a ⟶ b) → (X a ⟶ X b)} {f' : ∀ {a b : I}, (a ⟶ b) → (X' a ⟶ X' b)}
    (hf : ∀ {a b : I} (θ : a ⟶ b), SemifreePair.edge (f θ) =
      s.app (op ⦋1⦌) (ComposableArrows.mk₁ θ))
    (hf' : ∀ {a b : I} (θ : a ⟶ b), SemifreePair.edge (f' θ) =
      s'.app (op ⦋1⦌) (ComposableArrows.mk₁ θ))
    (hd : ∀ a ∈ Roots, ∀ q : ℤ, q ≠ 0 → (X a).module.toDGModule.HomologyVanishes q)
    (hd' : ∀ a ∈ Roots, ∀ q : ℤ, q ≠ 0 → (X' a).module.toDGModule.HomologyVanishes q)
    (γ : ∀ a, (X a).module.toDGModule.homology 0 ≃+ (X' a).module.toDGModule.homology 0)
    (hγs : ∀ a (c : r.obj a) m,
      γ a ((D.isoAt (hX a)).hom.hom c • m) = (D.isoAt (hX' a)).hom.hom c • γ a m)
    (hγ : ∀ {a b : I} (θ : a ⟶ b) m, γ b ((SemifreePair.ringHomologyMap (f θ)).map m) =
      (SemifreePair.ringHomologyMap (f' θ)).map (γ a m)) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) s s' := by
  obtain ⟨x, rfl⟩ := exists_sectionMap_toFamily hs hc
  obtain ⟨x', rfl⟩ := exists_sectionMap_toFamily hs' hc'
  have := (isCoCartesianFibration_familyToBase g).1
  have := quasicategory_coCartesianSections_point (toBase (singleModulesProj k) g)
    (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I))
  have := innerFibration_moduleFamilyProj k
  exact (areNaturallyEquivalentOver_of_vertexIso (M := nerveMap (𝟭 I)) rfl
    (hR.vertexIso_of_homologyEquiv D hX hX' hf hf' hd hd' γ hγs hγ)).comp_of_comm
      (toFamily (singleModulesProj k) g ≫ (singleModules k).ι)
      (lift g (SSet.const (NFin.pt.{u + 1} 1))) (by
        rw [Category.assoc, (isPullback_moduleOneProj (k := k)).w, ← Category.assoc, toFamily_comp,
          Category.assoc, comp_lift, Category.comp_id, SSet.comp_const])

end DerivedGeometry
