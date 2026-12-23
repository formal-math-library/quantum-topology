/-
Homotopies of simplicial spaces and their homotopy categories.
-/
import Canon.Lemmas.CircleCore.PathMorphisms
import Canon.Lemmas.HigherCat.LoopingBaseChange
import Canon.Lemmas.HigherFusion.Pants.PointedRetract

/-!
# Homotopies and homotopy categories

A path of objects of a simplicial space is an isomorphism of its homotopy category, naturally in the
path. Hence maps of simplicial spaces that are joined by a homotopy induce isomorphic functors, and
maps that lift against all monomorphisms induce equivalences. No Segal condition is needed.

## Main definitions and results

* `AdditionalLemmas.CircleCore.pathOf`, `AdditionalLemmas.CircleCore.homOfPoint`: the isomorphism of a path.
* `AdditionalLemmas.CircleCore.endsIso`: it is natural.
* `AdditionalLemmas.CircleCore.exists_section`, `AdditionalLemmas.CircleCore.exists_homotopy_over`
* `AdditionalLemmas.CircleCore.isEquivalence_hoCat_map_of_rlp`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open HigherFusion (subdiagram subdiagramι)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {X Y : NUpleSimplicialSpace.{0} 1}

/-- The path that is a point of a path space. -/
def pathOf {Z : SSet.{0}} (γ : (pathSpace Z) _⦋0⦌) : Δ[1] ⟶ Z :=
  lift (𝟙 _) (SSet.const γ) ≫ (ihom.ev Δ[1]).app Z

/-- The ends of the path. -/
theorem vertex_comp_pathOf {Z : SSet.{0}} (γ : (pathSpace Z) _⦋0⦌) (i : Fin 2) :
    intervalVertex i ≫ pathOf γ = SSet.const ((pathSpace.ev Z i).app _ γ) := by
  have h := SSet.const_comp (X := Δ[0]) γ (pathSpace.ev Z i)
  rw [← h, pathOf, pathSpace.ev, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift]
  simp only [Category.comp_id, SSet.comp_const]

/-- Maps send the path of a point to the path of its image. -/
theorem pathOf_comp {Z Z' : SSet.{0}} (γ : (pathSpace Z) _⦋0⦌) (f : Z ⟶ Z') :
    pathOf γ ≫ f = pathOf (((ihom Δ[1]).map f).app _ γ) := by
  rw [pathOf, pathOf, Category.assoc, ← ihom.ev_naturality, ← SSet.const_comp, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext : 1 <;> simp

/-- A path of paths, as a square: the sides of the second direction. -/
theorem lift_id_const_comp_uncurry {Z : SSet.{0}} (q : Δ[1] ⟶ pathSpace Z) {i : Fin 2}
    {δ : (pathSpace Z) _⦋0⦌} (h : intervalVertex i ≫ q = SSet.const δ) :
    lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ MonoidalClosed.uncurry q =
      pathOf δ := by
  have h' : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ q = (SSet.const δ : Δ[1] ⟶ _) := by
    have := congrArg (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ ·) h
    simpa [intervalVertex, SSet.comp_const] using this
  rw [pathOf, ← h', MonoidalClosed.uncurry_eq, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext : 1 <;> simp

variable (Y) in
/-- The morphism of the homotopy category that a path gives. -/
def homOfPoint (γ : (pathUple Y).Obj) :
    hoCat.mk (objMap (pathUple.ev Y 0) γ) ≅ hoCat.mk (objMap (pathUple.ev Y 1) γ) :=
  @asIso _ _ _ _ (pathHom (X := Y) (pathOf γ) (vertex_comp_pathOf γ 0) (vertex_comp_pathOf γ 1))
    (isIso_pathHom _ _ _)

/-- The isomorphisms of paths are natural for the classes of edges. -/
theorem homOfPoint_natural_edge {γ γ' : (pathUple Y).Obj}
    (e : ((pathUple Y).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource (pathUple Y).zeroSlice e = (pathUple Y).objZero γ)
    (ht : edgeTarget (pathUple Y).zeroSlice e = (pathUple Y).objZero γ') :
    (hoCat.map (pathUple.ev Y 0)).map (hoCat.homOfEdge e hs ht) ≫ (homOfPoint Y γ').hom =
      (homOfPoint Y γ).hom ≫ (hoCat.map (pathUple.ev Y 1)).map (hoCat.homOfEdge e hs ht) := by
  obtain ⟨hs₀, ht₀, h₀⟩ := hoCat.exists_map_homOfEdge_eq (pathUple.ev Y 0) e hs ht
  obtain ⟨hs₁, ht₁, h₁⟩ := hoCat.exists_map_homOfEdge_eq (pathUple.ev Y 1) e hs ht
  refine (congrArg (· ≫ _) h₀).trans (Eq.trans ?_ (congrArg (_ ≫ ·) h₁).symm)
  refine homOfEdge_comp_pathHom (X := Y) (pathOf (Z := Y.zeroSlice _⦋1⦌) e) (vertex_comp_pathOf _ 0)
    (vertex_comp_pathOf _ 1) _ _ (vertex_comp_pathOf γ 0) (vertex_comp_pathOf γ 1)
    (vertex_comp_pathOf γ' 0) (vertex_comp_pathOf γ' 1) ?_ ?_ hs₀ ht₀ hs₁ ht₁
  · exact (pathOf_comp _ _).trans ((congrArg pathOf hs).trans (pathOf_comp _ _).symm)
  · exact (pathOf_comp _ _).trans ((congrArg pathOf ht).trans (pathOf_comp _ _).symm)

/-- The isomorphisms of paths are natural for the classes of paths. -/
theorem homOfPoint_natural_path {γ γ' : (pathUple Y).Obj}
    (q : Δ[1] ⟶ (pathUple Y).obj (op (zeroIndex 1))) (h₀ : intervalVertex 0 ≫ q = SSet.const γ)
    (h₁ : intervalVertex 1 ≫ q = SSet.const γ') :
    (hoCat.map (pathUple.ev Y 0)).map (pathHom q h₀ h₁) ≫ (homOfPoint Y γ').hom =
      (homOfPoint Y γ).hom ≫ (hoCat.map (pathUple.ev Y 1)).map (pathHom q h₀ h₁) := by
  have e (i : Fin 2) {j : Fin 2} {δ : (pathUple Y).Obj} (h : intervalVertex j ≫ q = SSet.const δ) :
      intervalVertex j ≫ q ≫ (pathUple.ev Y i).app (op (zeroIndex 1)) =
        SSet.const (objMap (pathUple.ev Y i) δ) := by
    rw [← Category.assoc, h]
    exact SSet.const_comp _ _
  refine (congrArg (· ≫ _) (map_pathHom _ q h₀ h₁ (e 0 h₀) (e 0 h₁))).trans (Eq.trans ?_
    (congrArg (_ ≫ ·) (map_pathHom _ q h₀ h₁ (e 1 h₀) (e 1 h₁))).symm)
  exact (pathHom_comp_pathHom_of_square (X := Y) (MonoidalClosed.uncurry q)
    (pathSpace.comp_ev q 0).symm (lift_id_const_comp_uncurry q h₁) (lift_id_const_comp_uncurry q h₀)
    (pathSpace.comp_ev q 1).symm _ _ (vertex_comp_pathOf γ' 0) (vertex_comp_pathOf γ' 1)
    (vertex_comp_pathOf γ 0) (vertex_comp_pathOf γ 1) _ _).symm

/-- Isomorphisms that are natural for the classes of edges and of paths are natural. -/
theorem naturality_of_edges_paths {D : Type*} [Category D] {F G : hoCat X ⥤ D}
    (φ : ∀ x : X.Obj, F.obj (hoCat.mk x) ≅ G.obj (hoCat.mk x))
    (he : ∀ (x y : X.Obj) (a : (X.zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource X.zeroSlice a = X.objZero x) (ht : edgeTarget X.zeroSlice a = X.objZero y),
      IsNaturalFor φ (hoCat.homOfEdge a hs ht))
    (hp : ∀ (x y : X.Obj) (p : Δ[1] ⟶ X.obj (op (zeroIndex 1)))
      (h₀ : intervalVertex 0 ≫ p = SSet.const x) (h₁ : intervalVertex 1 ≫ p = SSet.const y),
      IsNaturalFor φ (pathHom p h₀ h₁)) {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) :
    IsNaturalFor φ f := by
  have path {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ h₁) :
      IsNaturalFor φ (hoCat.pathClass (x := x) (y := y) p h₀ h₁) := by
    let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
      fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
    have hg : X.map g.op ≫ X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op = 𝟙 _ := by
      rw [← X.map_comp, ← op_comp, show toZero _ ≫ g = 𝟙 _ from
        funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
          fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), op_id, X.map_id]
    have hg' : X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫ X.map g.op = 𝟙 _ := by
      rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, X.map_id]
    have e {i : Fin 2} {z : X.Obj} (h : intervalVertex i ≫ p = SSet.const (X.objZero z)) :
        intervalVertex i ≫ p ≫ X.map g.op = SSet.const z :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map g.op) h).trans
        ((SSet.const_comp _ _).trans (congrArg (fun t => SSet.const (t.app (op ⦋0⦌) z)) hg')))
    have e' : (p ≫ X.map g.op) ≫ X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op = p :=
      (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hg).trans (Category.comp_id p))
    have := hp x y (p ≫ X.map g.op) (e h₀) (e h₁)
    have h' {p' : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (h : p' = p) (h₀' h₁') :
        hoCat.pathClass (x := x) (y := y) p' h₀' h₁' = hoCat.pathClass p h₀ h₁ := by
      subst h
      rfl
    exact h' e' ((congrArg (intervalVertex 0 ≫ ·) e').trans h₀)
      ((congrArg (intervalVertex 1 ≫ ·) e').trans h₁) ▸ this
  refine hoCat.hom_induction (P := fun f => IsNaturalFor φ f) (fun x => ?_) (fun f a hf => ?_) f
  · rw [IsNaturalFor, F.map_id, G.map_id, Category.id_comp, Category.comp_id]
  · refine hf.comp ?_
    obtain ⟨b, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ :=
      mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm a)
    obtain ⟨s, hs⟩ := X.bijective_objZero.2 (edgeSource X.zeroSlice b)
    obtain ⟨t, ht⟩ := X.bijective_objZero.2 (edgeTarget X.zeroSlice b)
    have hp := hp₀.trans (congrArg SSet.const hs.symm)
    have hq := hq₀.trans (congrArg SSet.const ht.symm)
    have ha : hoCat.homMk a = hoCat.spanClass b p q hp₀ hp₁ hq₀ hq₁ :=
      congrArg hoCat.homMk (SSet.yonedaEquiv.symm_apply_eq.1 h)
    rw [ha]
    have := hoCat.isIso_pathClass p hp hp₁
    refine (path p hp hp₁).of_comp_left ?_
    rw [hoCat.pathClass_comp_spanClass hs.symm ht.symm p q hp₀ hp₁ hq₀ hq₁ hp hq]
    exact IsNaturalFor.comp (he _ _ _ _ _) (path q hq hq₁)

variable (Y) in
/-- **The two ends of a path are isomorphic**, naturally. -/
def endsIso : hoCat.map (pathUple.ev Y 0) ≅ hoCat.map (pathUple.ev Y 1) :=
  NatIso.ofComponents (fun c => homOfPoint Y c.as) fun {_ _} f =>
    naturality_of_edges_paths (F := hoCat.map (pathUple.ev Y 0))
      (G := hoCat.map (pathUple.ev Y 1)) (fun γ => homOfPoint Y γ)
      (fun _ _ => homOfPoint_natural_edge) (fun _ _ => homOfPoint_natural_path) f

section TrivialFibrations

variable {A P : NUpleSimplicialSpace.{0} 1} {p : P ⟶ Y}
  (hp : (MorphismProperty.monomorphisms (NUpleSimplicialSpace.{0} 1)).rlp p)

include hp

/-- A trivial fibration has a section. -/
theorem exists_section : ∃ s : Y ⟶ P, s ≫ p = 𝟙 Y := by
  have hS ⦃K K' : (Fin 1 → SimplexCategory)ᵒᵖ⦄ (φ : K ⟶ K') :
      (⊥ : (Y.obj K).Subcomplex) ≤ (⊥ : (Y.obj K').Subcomplex).preimage (Y.map φ) := bot_le
  have : Mono (subdiagramι hS) :=
    have (K : (Fin 1 → SimplexCategory)ᵒᵖ) : Mono ((subdiagramι hS).app K) :=
      inferInstanceAs (Mono (⊥ : (Y.obj K).Subcomplex).ι)
    NatTrans.mono_of_mono_app _
  have hl := hp (subdiagramι hS) this
  have sq : CommSq
      ({ app K := SSet.Subcomplex.isInitialBot.to (P.obj K)
         naturality K K' φ := SSet.Subcomplex.isInitialBot.hom_ext _ _ } : subdiagram hS ⟶ P)
      (subdiagramι hS) p (𝟙 Y) :=
    ⟨NatTrans.ext (funext fun K => SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- **Two maps with one image under a trivial fibration are homotopic** over that image. -/
theorem exists_homotopy_over {a b : A ⟶ P} (h : a ≫ p = b ≫ p) :
    ∃ H : A ⟶ pathUple P, H ≫ pathUple.ev P 0 = a ∧ H ≫ pathUple.ev P 1 = b ∧
      H ≫ pathUple.map p = (a ≫ p) ≫ pathUple.const Y := by
  let i : A ⋙ tensorLeft (∂Δ[1] : SSet.{0}) ⟶ A ⋙ tensorLeft Δ[1] :=
    { app K := (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ▷ A.obj K
      naturality K K' φ := whisker_exchange _ _ }
  have : Mono i :=
    have (K : (Fin 1 → SimplexCategory)ᵒᵖ) : Mono (i.app K) :=
      have (l : SimplexCategoryᵒᵖ) : Mono ((i.app K).app l) := (mono_iff_injective _).2 fun x y h =>
        Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.ext_iff.1 h).2
      NatTrans.mono_of_mono_app _
    NatTrans.mono_of_mono_app _
  have hl := hp i this
  let t : A ⋙ tensorLeft (∂Δ[1] : SSet.{0}) ⟶ P :=
    { app K := boundaryOneTensorDesc (a.app K) (b.app K)
      naturality K K' φ := by
        refine (whiskerLeft_boundaryOneTensorDesc _ _ _).trans ?_
        rw [a.naturality, b.naturality]
        ext l x
        exact (apply_ite ((P.map φ).app l) _ _ _).symm }
  let d : A ⋙ tensorLeft Δ[1] ⟶ Y :=
    { app K := snd _ _ ≫ (a ≫ p).app K
      naturality K K' φ := by
        refine (whiskerLeft_snd_assoc _ _ _).trans ?_
        rw [(a ≫ p).naturality, Category.assoc] }
  have sq : CommSq t i p d := ⟨by
    ext K l x
    refine (apply_ite ((p.app K).app l) _ _ _).trans ?_
    have h' := congrArg (fun t => (t.app K).app l x.2) h
    split_ifs
    · rfl
    · exact h'.symm⟩
  have h₀ (K : (Fin 1 → SimplexCategory)ᵒᵖ) := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (congrArg (fun t => t.app K) sq.fac_left)
  refine ⟨{ app K := MonoidalClosed.curry (sq.lift.app K)
            naturality K K' φ := ?_ }, ?_, ?_, ?_⟩
  · refine (MonoidalClosed.curry_natural_left _ _).symm.trans
      (Eq.trans ?_ (MonoidalClosed.curry_natural_right _ _))
    exact congrArg MonoidalClosed.curry (sq.lift.naturality φ)
  · ext K : 2
    exact (pathSpace.comp_ev _ 0).trans ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
      (h₀ K).1)
  · ext K : 2
    exact (pathSpace.comp_ev _ 1).trans ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
      (h₀ K).2)
  · ext K : 2
    refine (MonoidalClosed.curry_natural_right _ _).symm.trans
      (Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _))
    refine congrArg MonoidalClosed.curry ((congrArg (fun t => t.app K) sq.fac_right).trans ?_)
    exact (whiskerLeft_snd _ _).symm

/-- **Trivial fibrations of simplicial spaces are equivalences of homotopy categories.** -/
theorem isEquivalence_hoCat_map_of_rlp : (hoCat.map p).IsEquivalence := by
  obtain ⟨s, hs⟩ := exists_section hp
  obtain ⟨H, h₀, h₁, -⟩ := exists_homotopy_over hp (a := p ≫ s) (b := 𝟙 P)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  let e : hoCat P ≌ hoCat Y := CategoryTheory.Equivalence.mk (hoCat.map p) (hoCat.map s)
    (eqToIso (by rw [← hoCat.map_comp, h₁, hoCat.map_id]) ≪≫
      (Functor.isoWhiskerLeft (hoCat.map H) (endsIso P)).symm ≪≫
      eqToIso (by rw [← hoCat.map_comp, ← hoCat.map_comp, h₀]))
    (eqToIso (by rw [← hoCat.map_comp, hs, hoCat.map_id]))
  exact e.isEquivalence_functor

end TrivialFibrations

end AdditionalLemmas.CircleCore

end
