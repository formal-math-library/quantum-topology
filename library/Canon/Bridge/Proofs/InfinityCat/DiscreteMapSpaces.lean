import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointColimit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.SpacesIsDiscrete

/-!
# Maps from the point to discrete spaces

The mapping space from the point to the discrete space of a set `T` is weakly equivalent to the
discrete simplicial set of `T`: a family of arrows out of the point goes to the element that its
arrow at each vertex picks.

## Main results

* `InfinityCat.DiscreteMapSpaces.component_eq_of_edge`
* `InfinityCat.DiscreteMapSpaces.exists_toDiscrete`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  DerivedGeometry SimplicialCategory

noncomputable section

namespace InfinityCat.DiscreteMapSpaces

/-- The arrow at the vertex `x` of a family of arrows on `M`. -/
abbrev edgeAt {M C : SSet.{u}} (h : M ⊗ Δ[1] ⟶ C) (x : M _⦋0⦌) : C _⦋1⦌ :=
  h.app _ (M.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))

/-- A map on the vertices moves the arrows along. -/
theorem edgeAt_whiskerRight {M M' C : SSet.{u}} (j : M' ⟶ M) (h : M ⊗ Δ[1] ⟶ C)
    (x : M' _⦋0⦌) : edgeAt (j ▷ Δ[1] ≫ h) x = edgeAt h (j.app _ x) :=
  congrArg (h.app _) (Prod.ext (σ_naturality_apply j 0 x) rfl)

/-- In the nerve of a category, the arrows of a family between constant maps agree at the two
ends of an edge. -/
theorem component_eq_of_edge {M : SSet.{max u v}} {D : Type u} [Category.{v} D] (a b : D)
    (h : M ⊗ Δ[1] ⟶ nerve D) (h₀ : ι₀ ≫ h = SSet.const (nerveEquiv.symm a))
    (h₁ : ι₁ ≫ h = SSet.const (nerveEquiv.symm b)) {x y : M _⦋0⦌} (e : SSet.Edge x y) :
    edgeAt h x = edgeAt h y := by
  let ι : (Δ[1] : SSet.{max u v}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let v₀ : (Δ[1] : SSet.{max u v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{max u v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have s₁ : (Δ[1] : SSet.{max u v}).δ 1 ι = v₀ :=
    SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have s₀ : (Δ[1] : SSet.{max u v}).δ 0 ι = v₁ :=
    SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  let fx : SSet.Edge (X := M ⊗ Δ[1]) (x, v₀) (x, v₁) := Edge.mk (M.σ 0 x, ι)
    (Prod.ext (δ_comp_σ_succ_apply (i := 0) x) s₁) (Prod.ext (δ_comp_σ_self_apply (i := 0) x) s₀)
  let fy : SSet.Edge (X := M ⊗ Δ[1]) (y, v₀) (y, v₁) := Edge.mk (M.σ 0 y, ι)
    (Prod.ext (δ_comp_σ_succ_apply (i := 0) y) s₁) (Prod.ext (δ_comp_σ_self_apply (i := 0) y) s₀)
  let d : SSet.Edge (X := M ⊗ Δ[1]) (x, v₀) (y, v₁) := Edge.mk (e.edge, ι)
    (Prod.ext e.src_eq s₁) (Prod.ext e.tgt_eq s₀)
  let g₀ : SSet.Edge (X := M ⊗ Δ[1]) (x, v₀) (y, v₀) :=
    Edge.mk (e.edge, (Edge.id v₀).edge) (Prod.ext e.src_eq (Edge.id v₀).src_eq)
      (Prod.ext e.tgt_eq (Edge.id v₀).tgt_eq)
  let g₁ : SSet.Edge (X := M ⊗ Δ[1]) (x, v₁) (y, v₁) :=
    Edge.mk (e.edge, (Edge.id v₁).edge) (Prod.ext e.src_eq (Edge.id v₁).src_eq)
      (Prod.ext e.tgt_eq (Edge.id v₁).tgt_eq)
  let ei : SSet.Edge v₀ v₁ := Edge.mk ι s₁ s₀
  let t₁ : SSet.Edge.CompStruct fx g₁ d :=
    Edge.CompStruct.mk ((Edge.CompStruct.idComp e).simplex, (Edge.CompStruct.compId ei).simplex)
      (Prod.ext (Edge.CompStruct.idComp e).d₂ (Edge.CompStruct.compId ei).d₂)
      (Prod.ext (Edge.CompStruct.idComp e).d₀ (Edge.CompStruct.compId ei).d₀)
      (Prod.ext (Edge.CompStruct.idComp e).d₁ (Edge.CompStruct.compId ei).d₁)
  let t₀ : SSet.Edge.CompStruct g₀ fy d :=
    Edge.CompStruct.mk ((Edge.CompStruct.compId e).simplex, (Edge.CompStruct.idComp ei).simplex)
      (Prod.ext (Edge.CompStruct.compId e).d₂ (Edge.CompStruct.idComp ei).d₂)
      (Prod.ext (Edge.CompStruct.compId e).d₀ (Edge.CompStruct.idComp ei).d₀)
      (Prod.ext (Edge.CompStruct.compId e).d₁ (Edge.CompStruct.idComp ei).d₁)
  have hv₀ : ∀ z, h.app (op ⦋0⦌) (z, v₀) = nerveEquiv.symm a := fun z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) z).trans (SSet.const_app_vertex _ z)
  have hv₁ : ∀ z, h.app (op ⦋0⦌) (z, v₁) = nerveEquiv.symm b := fun z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) z).trans (SSet.const_app_vertex _ z)
  let H := fun {p q : (M ⊗ Δ[1]) _⦋0⦌} (f : SSet.Edge p q) {c c' : D}
      (hp : h.app _ p = nerveEquiv.symm c) (hq : h.app _ q = nerveEquiv.symm c') =>
    ((f.map h).ofEq hp hq : SSet.Edge (nerveEquiv.symm c) (nerveEquiv.symm c'))
  have hid₀ : H g₀ (hv₀ x) (hv₀ y) = (Edge.id (X := nerve D) (nerveEquiv.symm a)) := by
    refine SSet.Edge.ext ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋1⦌)) e.edge).trans ?_
    exact congrArg (fun φ => (nerve D).map φ _)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hid₁ : H g₁ (hv₁ x) (hv₁ y) = (Edge.id (X := nerve D) (nerveEquiv.symm b)) := by
    refine SSet.Edge.ext ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e.edge).trans ?_
    exact congrArg (fun φ => (nerve D).map φ _)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  let T₁ : SSet.Edge.CompStruct (H fx (hv₀ x) (hv₁ x)) (H g₁ (hv₁ x) (hv₁ y))
      (H d (hv₀ x) (hv₁ y)) := Edge.CompStruct.mk _ (t₁.map h).d₂ (t₁.map h).d₀ (t₁.map h).d₁
  let T₀ : SSet.Edge.CompStruct (H g₀ (hv₀ x) (hv₀ y)) (H fy (hv₀ y) (hv₁ y))
      (H d (hv₀ x) (hv₁ y)) := Edge.CompStruct.mk _ (t₀.map h).d₂ (t₀.map h).d₀ (t₀.map h).d₁
  have k₁ := nerve.homEquiv_comp T₁
  have k₀ := nerve.homEquiv_comp T₀
  rw [hid₁, nerve.homEquiv_id] at k₁
  rw [hid₀, nerve.homEquiv_id] at k₀
  have k := ((Category.comp_id _).symm.trans k₁).trans (((Category.id_comp _).symm.trans k₀).symm)
  exact congrArg Edge.edge (nerve.homEquiv.injective k)

variable (T : Type u)

/-- The map from the point picking an element. -/
def pointMap (t : T) : (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ : Kan.{u}) ⟶
    discreteKanComplex.obj T :=
  ObjectProperty.homMk { app := fun _ => ↾fun _ => (t : T) }

/-- Every map from the point to a discrete space picks an element. -/
theorem exists_eq_pointMap
    (f : (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ : Kan.{u}) ⟶ discreteKanComplex.obj T) :
    ∃ t, f = pointMap T t := by
  refine ⟨f.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ObjectProperty.hom_ext _ ?_⟩
  refine hom_ext_constant fun x => ?_
  exact congrArg (f.hom.app _) (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- The chain of components of a map from the point that picks an element. -/
abbrev pointComponents (t : T) : ComposableArrows (Type u) 1 :=
  ComposableArrows.mk₁ (componentsFunctor.map (pointMap T t))

theorem pointComponents_injective : Function.Injective (pointComponents T) := by
  intro t t' h
  have e := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  simp at e
  exact congrArg (fun f => π₀.lift (X := ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{u}))
    (fun s => (s : T)) (fun a b ε => ε.src_eq.symm.trans ε.tgt_eq)
    (f (π₀.mk (stdSimplex.obj₀Equiv.symm 0)))) e

/-- The components of the arrow of a map of spaces. -/
theorem componentsMap_app_ofNerve (x : ComposableArrows Kan.{u} 1) :
    componentsMap.app (op ⦋1⦌) ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) x) =
      x ⋙ componentsFunctor :=
  CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_componentsFunctor 1 x

/-- The vertex of the discrete space of `T`. -/
abbrev discreteVertex : kanComplexNerve.{u} _⦋0⦌ :=
  CoherentNerve.vertexOf (discreteKanComplex.obj T)

/-- An arrow of spaces from the point to a discrete space picks an element. -/
theorem exists_eq_ofNerve_pointMap (e : kanComplexNerve.{u} _⦋1⦌)
    (h₀ : kanComplexNerve.{u}.δ 1 e = kanComplexNerve.point)
    (h₁ : kanComplexNerve.{u}.δ 0 e = discreteVertex T) :
    ∃ t, e =
      (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointMap T t)) := by
  have key : ∀ (A B : Kan.{u}) (f : A ⟶ B),
      A = kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ → B = discreteKanComplex.obj T →
      ∃ t, (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointMap T t)) := by
    rintro A B f rfl rfl
    obtain ⟨t, rfl⟩ := exists_eq_pointMap T f
    exact ⟨t, rfl⟩
  obtain ⟨t, ht⟩ := key _ _ ((CoherentNerve.underlying e).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))
    (congrArg (fun v : kanComplexNerve.{u} _⦋0⦌ => v.obj ⟨⟨0⟩⟩) h₀)
    (congrArg (fun v : kanComplexNerve.{u} _⦋0⦌ => v.obj ⟨⟨0⟩⟩) h₁)
  exact ⟨t, (CoherentNerve.eq_ofOrderFunctor_mk₁ e).trans ht⟩

/-- A map out of the point into a mapping space is determined by its arrow. -/
theorem vertex_ext_of_edgeAt {C : SSet.{u}} {a b : C _⦋0⦌} {x y : (SSet.mapSpace C a b) _⦋0⦌}
    (h : edgeAt (mapSpaceEval C a b) x = edgeAt (mapSpaceEval C a b) y) : x = y := by
  have e : MapSpace.family (SSet.const x : Δ[0] ⟶ SSet.mapSpace C a b) =
      MapSpace.family (SSet.const y) := by
    ext d ⟨p, s⟩
    let g : ⦋1⦌ ⟶ ⦋1⦌ := 𝟙 _
    have hs : ∀ z : (SSet.mapSpace C a b) _⦋0⦌,
        ((SSet.mapSpace C a b).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z, s) =
          (SSet.mapSpace C a b ⊗ Δ[1]).map (stdSimplex.objEquiv s).op
            ((SSet.mapSpace C a b).σ 0 z, stdSimplex.objEquiv.symm g) := fun z => by
      refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ (ConcreteCategory.congr_hom ((SSet.mapSpace C a b).map_comp
          (SimplexCategory.σ 0).op (stdSimplex.objEquiv s).op) z)
        exact congrArg (fun φ => (SSet.mapSpace C a b).map φ z)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
      · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    change (mapSpaceEval C a b).app d ((SSet.mapSpace C a b).map _ x, s) =
      (mapSpaceEval C a b).app d ((SSet.mapSpace C a b).map _ y, s)
    exact (congrArg _ (hs x)).trans ((NatTrans.naturality_apply (mapSpaceEval C a b)
      (stdSimplex.objEquiv s).op _).trans ((congrArg (C.map (stdSimplex.objEquiv s).op) h).trans
        ((NatTrans.naturality_apply (mapSpaceEval C a b) (stdSimplex.objEquiv s).op _).symm.trans
          (congrArg _ (hs y).symm))))
  have e' : (SSet.const x : Δ[0] ⟶ SSet.mapSpace C a b) = SSet.const y := by
    refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine MonoidalClosed.uncurry_injective ?_
    ext m p
    exact congrArg (fun f => f.app m (p.2, p.1)) e
  have := congrArg SSet.yonedaEquiv e'
  rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this

/-- The tautological family of arrows from the point to a discrete space. -/
abbrev discreteEval := mapSpaceEval kanComplexNerve.{u} kanComplexNerve.point (discreteVertex T)

/-- The mapping space from the point to a discrete space is weakly equivalent to the discrete
simplicial set, by the element that each arrow picks. -/
theorem exists_toDiscrete :
    ∃ R : SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point (discreteVertex T) ⟶
        HigherCat.discrete.obj (ULift.{u + 1} T),
      HigherCat.IsWeakEquivalence R ∧ ∀ {M : SSet.{u + 1}}
        (θ : M ⟶ SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point (discreteVertex T))
        (x : M _⦋0⦌) (t : T), edgeAt (MapSpace.family θ ≫ componentsMap) x = pointComponents T t →
          R.app _ (θ.app _ x) = ULift.up t := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  let K := SSet.mapSpace kanComplexNerve.{u} kanComplexNerve.point (discreteVertex T)
  have key : ∀ x : K _⦋0⦌, ∃ t, edgeAt (discreteEval T) x =
      (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointMap T t)) := by
    intro x
    refine exists_eq_ofNerve_pointMap T _ ?_ ?_
    · refine (δ_naturality_apply (mapSpaceEval kanComplexNerve.{u} _ _) 1 _).symm.trans ?_
      refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (MapSpace.ι₀_eval (C := kanComplexNerve.{u})) (op ⦋0⦌)) x).trans
          (SSet.const_app_vertex _ x))
      exact congrArg ((mapSpaceEval kanComplexNerve.{u} _ _).app (op ⦋0⦌))
        (show ((K ⊗ Δ[1] : SSet.{u + 1}).δ 1
            (K.σ 0 x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) =
          (x, stdSimplex.obj₀Equiv.symm 0) from Prod.ext (δ_comp_σ_succ_apply (i := 0) x)
            (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    · refine (δ_naturality_apply (mapSpaceEval kanComplexNerve.{u} _ _) 0 _).symm.trans ?_
      refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (MapSpace.ι₁_eval (C := kanComplexNerve.{u})) (op ⦋0⦌)) x).trans
          (SSet.const_app_vertex _ x))
      exact congrArg ((mapSpaceEval kanComplexNerve.{u} _ _).app (op ⦋0⦌))
        (show ((K ⊗ Δ[1] : SSet.{u + 1}).δ 0
            (K.σ 0 x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) =
          (x, stdSimplex.obj₀Equiv.symm 1) from Prod.ext (δ_comp_σ_self_apply (i := 0) x)
            (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
  have hcomp : ∀ {x : K _⦋0⦌} {t : T}, edgeAt (discreteEval T) x =
      (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointMap T t)) →
      edgeAt (discreteEval T ≫ componentsMap) x = pointComponents T t := fun {x t} e =>
    (congrArg (componentsMap.app (op ⦋1⦌)) e).trans ((componentsMap_app_ofNerve _).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  choose r hr using key
  have huniq : ∀ (x : K _⦋0⦌) (t : T),
      edgeAt (discreteEval T ≫ componentsMap) x = pointComponents T t → r x = t :=
    fun x t e => pointComponents_injective T ((hcomp (hr x)).symm.trans e)
  have hconst : ∀ {x y : K _⦋0⦌}, SSet.Edge x y → r x = r y := fun {x y} e =>
    huniq x _ ((component_eq_of_edge (componentsFunctor.obj
        (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩)) (componentsFunctor.obj (discreteKanComplex.obj T))
      (discreteEval T ≫ componentsMap)
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ componentsMap) (MapSpace.ι₀_eval (C := kanComplexNerve.{u})))).trans
          ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))))
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ componentsMap) (MapSpace.ι₁_eval (C := kanComplexNerve.{u})))).trans
          ((const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))) e).trans
            (hcomp (hr y)))
  let g : π₀ K → ULift.{u + 1} T :=
    π₀.lift (fun x => ULift.up (r x)) fun x y e => congrArg ULift.up (hconst e)
  have hg : Function.Bijective g := by
    refine ⟨?_, fun t => ?_⟩
    · intro p q h
      induction p using π₀.rec with
      | mk x =>
        induction q using π₀.rec with
        | mk y =>
          have h' : r x = r y := congrArg ULift.down h
          exact congrArg π₀.mk (vertex_ext_of_edgeAt ((hr x).trans ((congrArg
            (fun s => (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌)
              (ComposableArrows.mk₁ (pointMap T s))) h').trans (hr y).symm)))
    · let e := (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (pointMap T t.down))
      have hend : ∀ (j : Fin 2) (v : kanComplexNerve.{u} _⦋0⦌),
          (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm j) = v →
          lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
            snd _ _ ≫ SSet.yonedaEquiv.symm e = SSet.const v := fun j v hv => by
        rw [lift_snd_assoc, const_comp, hv]
      obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq (a := kanComplexNerve.point.{u})
        (b := discreteVertex T) (snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ SSet.yonedaEquiv.symm e)
        (hend 0 _ ((KanNerveConstColimit.eq_vertexOf _).trans
          (KanNerveConstColimit.eq_vertexOf _).symm))
        (hend 1 _ (KanNerveConstColimit.eq_vertexOf _))
      let x := φ.app _ (stdSimplex.obj₀Equiv.symm 0)
      refine ⟨π₀.mk x, ULift.ext _ _ (huniq x _ (hcomp ?_))⟩
      rw [← edgeAt_whiskerRight φ (discreteEval T)]
      refine (congrArg (fun h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{u} =>
        edgeAt h _) hφ).trans ?_
      exact SSet.yonedaEquiv.apply_symm_apply e
  refine ⟨HigherCat.discreteHomEquiv.symm g, ?_, fun {M} θ x t e => ?_⟩
  · let Z : Kan.{u} := kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩
    let _ : ∀ c, Unique (Z.obj.obj c) := fun c ↦
      { default := SSet.stdSimplex.const 0 0 c
        uniq := fun _ ↦ SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _ }
    obtain ⟨ν, -, hν⟩ := KanExtensions.exists_mappingUnit Z (discreteKanComplex.obj T)
    have hν' : HigherCat.IsWeakEquivalence ν := (HigherCat.Bridge.isWeakEquivalence_iff _).1 hν
    have hK : HigherCat.IsWeakEquivalence (HigherCat.discreteHomEquiv.symm
        (id : π₀ K → π₀ K)) := by
      rw [show K = SSet.mapSpace kanComplexNerve.{u} (CoherentNerve.vertexOf Z)
        (discreteVertex T) from congrArg (SSet.mapSpace kanComplexNerve.{u} · _)
          (KanNerveConstColimit.eq_vertexOf _)]
      refine (HigherCat.isWeakEquivalence_toComponents_iff_of_isWeakEquivalence hν').1 ?_
      refine (HigherCat.isWeakEquivalence_toComponents_iff_of_iso
        ((show CoherentNerve.liftedHom Z (discreteKanComplex.obj T) ≅
            HigherCat.discrete.obj (ULift.{u + 1} T) from
          SSet.uliftFunctor.{u + 1, u}.mapIso (SSet.pointsIso Z.obj _)))).2 ?_
      exact HigherCat.isWeakEquivalence_toComponents_discrete _
    have e := HigherCat.toComponents_comp (HigherCat.discreteHomEquiv.symm g)
    rw [Equiv.apply_symm_apply] at e
    rw [← e]
    exact hK.comp ((HigherCat.isWeakEquivalence_discrete_map_iff _).2 hg)
  · refine (HigherCat.discreteHomEquiv_symm_app g _).trans (congrArg ULift.up (huniq _ _ ?_))
    rw [← edgeAt_whiskerRight θ (discreteEval T ≫ componentsMap)]
    exact e

end InfinityCat.DiscreteMapSpaces

end
