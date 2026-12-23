import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedAdjointIf
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# Adjunctions in the ordered nerve are adjunctions of the order

A pair of morphisms is adjoint in the nerve of a category with ordered hom-sets, with the ends
labelled, only if `𝟙 ≤ l ≫ r` and `r ≫ l ≤ 𝟙`.  The vertices of sequences of invertible chains
form a Kan fibration with discrete fibres, so the labelled chains meet every path component of a
level with labelled vertices exactly once.  A 2-morphism then gives an inequality, and by
antisymmetry an invertible one gives an equality.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.bijective_mapπ₀_labelledChains`
* `CobordismProgram.HalfDualizableTarget.le_of_isAdjointPair_labelledSpace`
* `CobordismProgram.HalfDualizableTarget.le_of_isRightAdjointHom`
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram.HalfDualizableTarget

variable {C : OrderedCat}

/-! ### The vertices form a fibration with discrete fibres -/

section Fibres

variable (a b : SimplexCategory)

/-- The functor to the vertex `v` of a sequence of invertible chains. -/
abbrev vertexFunctor (v : Fin (a.len + 1)) :
    Core (Fin (a.len + 1) ⥤ ChainCat C b) ⥤ Core (Fin 1 ⥤ ChainCat C b) :=
  (restrictChain (ChainCat C b) (SimplexCategory.const ⦋0⦌ a v)).core

/-- An isomorphism at every vertex is the restriction of an isomorphism of sequences. -/
theorem exists_lift_vertexFunctor (e : Core (Fin (a.len + 1) ⥤ ChainCat C b))
    (y : Fin (a.len + 1) → Core (Fin 1 ⥤ ChainCat C b))
    (β : (Functor.pi' fun v => vertexFunctor a b v).obj e ⟶ y) :
    ∃ (e' : Core (Fin (a.len + 1) ⥤ ChainCat C b)) (ε : e ⟶ e')
      (h : (Functor.pi' fun v => vertexFunctor a b v).obj e' = y),
      (Functor.pi' fun v => vertexFunctor a b v).map ε = β ≫ eqToHom h.symm := by
  let F := e.of.copyObj (fun v => (y v).of.obj 0) fun v => (β v).iso.app 0
  have hF : ∀ v, (restrictChain (ChainCat C b) (SimplexCategory.const ⦋0⦌ a v)).obj F = (y v).of :=
    fun v => ComposableArrows.ext₀ rfl
  refine ⟨Core.mk F, ⟨e.of.isoCopyObj _ _⟩, funext fun v => congrArg Core.mk (hF v),
    funext fun v => Core.hom_ext (NatTrans.ext (funext fun j => ?_))⟩
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [Pi.comp_apply, Functor.eqToHom_proj, coreCategory_comp_iso, Iso.trans_hom, NatTrans.comp_app,
    core_eqToHom_iso_hom, eqToHom_app]
  exact (Category.comp_id _).symm

/-- The nerve of a power of a category is the power of the nerve. -/
def nerveVertexPowerIso (D : Type) [Category.{0} D] :
    nerve (Fin (a.len + 1) → D) ≅ (vertexPower.obj (op a)).obj (nerve D) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun (G : Fin (n.unop.len + 1) ⥤ (Fin (a.len + 1) → D)) v => G ⋙ Pi.eval _ v
      invFun := fun s => Functor.pi' fun v => (show Fin (n.unop.len + 1) ⥤ D from s v)
      left_inv := fun _ => Functor.pi_ext _ _ fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

/-- The vertex map of a level of the nerve. -/
abbrev levelVertices : nerve (Core (Fin (a.len + 1) ⥤ ChainCat C b)) ⟶
    (vertexPower.obj (op a)).obj (nerve (Core (Fin 1 ⥤ ChainCat C b))) :=
  (((vertexMaps 1).app ((splitFirst 1).obj (orderedNerve.obj C))).app (op a)).app
    (op fun _ : Fin 1 => b)

/-- The vertices form a Kan fibration. -/
theorem fibration_levelVertices : Fibration (levelVertices (C := C) a b) := by
  have : Fibration (nerveMap (Functor.pi' fun v => vertexFunctor (C := C) a b v)) :=
    fibration_nerveMap_of_exists_lift _ (exists_lift_vertexFunctor a b)
  rw [show levelVertices (C := C) a b = nerveMap (Functor.pi' fun v => vertexFunctor a b v) ≫
    (nerveVertexPowerIso a (Core (Fin 1 ⥤ ChainCat C b))).hom from rfl]
  infer_instance

variable {x : Fin 2 → C} {g : LabelMap C} (hg : g.IsAt x)

/-- The labels of a level. -/
abbrev levelLabels (g : LabelMap C) :
    (vertexPower.obj (op a)).obj ((SimplicialObject.const Type).obj (Fin 2)) ⟶
      (vertexPower.obj (op a)).obj (nerve (Core (Fin 1 ⥤ ChainCat C b))) :=
  (((vertexPowers 1).map g).app (op a)).app (op fun _ : Fin 1 => b)

include hg in
/-- The label `p` is at the constant point on its object. -/
theorem app_eq_const (n : SimplexCategory) (p : Fin 2) :
    (g.app (op fun _ : Fin 1 => b)).app (op n) p = (Functor.const (Fin (n.len + 1))).obj
      (Core.mk ((Functor.const (Fin 1)).obj (⟨x p⟩ : ChainCat C b))) :=
  (NatTrans.naturality_apply (g.app (op fun _ : Fin 1 => b))
    (SimplexCategory.const n ⦋0⦌ 0).op p).trans ((congrArg _ (hg _ p)).trans rfl)

include hg in
/-- The labelled chains are the strict fibre product of the vertices and the labels. -/
theorem isPullback_labelChains :
    IsPullback (labelChains C x (op a) (op fun _ : Fin 1 => b))
      (labelVertices C x (op a) (op fun _ : Fin 1 => b)) (levelVertices a b)
      (levelLabels a b g) := by
  have w : labelChains C x (op a) (op fun _ : Fin 1 => b) ≫ levelVertices a b =
      labelVertices C x (op a) (op fun _ : Fin 1 => b) ≫ levelLabels a b g :=
    labelChains_comp_vertexMaps hg (op a) (op fun _ : Fin 1 => b)
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  induction n using Opposite.rec with | _ n
  rw [Limits.Types.isPullback_iff]
  refine ⟨congrArg (fun φ => φ.app (op n)) w, ?_, ?_⟩
  · rintro (F : Fin (a.len + 1) ⥤ ChainCat (labelCat C x) b)
      (F' : Fin (a.len + 1) ⥤ ChainCat (labelCat C x) b) ⟨h, h'⟩
    have hK : F ⋙ ChainCat.map (labelIncl C x) b = F' ⋙ ChainCat.map (labelIncl C x) b :=
      congrArg (fun G : Fin (n.len + 1) ⥤ Core (Fin (a.len + 1) ⥤ ChainCat C b) => (G.obj 0).of) h
    have : (ChainCat.map (labelIncl C x) b).Faithful :=
      ⟨fun e => ChainCat.hom_ext fun t => InducedCategory.hom_ext (congrArg (entries · t) e)⟩
    refine CategoryTheory.Functor.ext (fun v => ChainCat.ext (congrFun h' v)) fun u v f =>
      (ChainCat.map (labelIncl C x) b).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom hK f
  · intro (G : Fin (n.len + 1) ⥤ Core (Fin (a.len + 1) ⥤ ChainCat C b))
      (i : Fin (a.len + 1) → Fin 2) hG
    have hv : ∀ v, G ⋙ vertexFunctor a b v = (Functor.const (Fin (n.len + 1))).obj
        (Core.mk ((Functor.const (Fin 1)).obj (⟨x (i v)⟩ : ChainCat C b))) := fun v =>
      (congrFun hG v).trans (app_eq_const b hg n (i v))
    have hc : ∀ t : Fin (n.len + 1), ∃ h : G.obj 0 = G.obj t,
        G.map (homOfLE (Fin.zero_le t)) = eqToHom h := fun t =>
      core_exists_eq_eqToHom _ fun v => by
        obtain ⟨h, e⟩ := exists_map_eq_eqToHom_of_comp_eq G (vertexFunctor a b v)
          ((Functor.const (Fin (n.len + 1))).obj (0 : Fin 1))
          ((Functor.const (Fin 1)).obj (Core.mk ((Functor.const (Fin 1)).obj
            (⟨x (i v)⟩ : ChainCat C b)))) (hv v) (homOfLE (Fin.zero_le t))
        exact ⟨congrArg (fun X : Core (Fin 1 ⥤ ChainCat C b) => X.of.obj 0) h,
          (congrArg (fun g => g.iso.hom.app (0 : Fin 1)) e).trans (core_eqToHom_iso_hom_app h _)⟩
    have hi : ∀ v, (G.obj 0).of.obj v = ⟨x (i v)⟩ := fun v =>
      congrArg (fun X : Core (Fin 1 ⥤ ChainCat C b) => X.of.obj 0) (Functor.congr_obj (hv v) 0)
    let F := (G.obj 0).of.copyObj (fun v => ⟨x (i v)⟩) fun v => eqToIso (hi v)
    let := (labelCat C x).order
    let s : Fin (a.len + 1) ⥤ ChainCat (labelCat C x) b :=
      { obj := fun v => ⟨i v⟩
        map := fun f => ⟨fun t => InducedCategory.homMk (entries (F.map f) t),
          fun _ _ h => (entries (F.map f)).mono h⟩
        map_id := fun v => ChainCat.hom_ext fun t =>
          InducedCategory.hom_ext (congrArg (entries · t) (F.map_id v))
        map_comp := fun f f' => ChainCat.hom_ext fun t =>
          InducedCategory.hom_ext (congrArg (entries · t) (F.map_comp f f')) }
    refine ⟨s, ?_, rfl⟩
    refine Eq.trans ?_ (comp_eq_comp_of_forall_eqToHom G hc
      ((Functor.const (Fin (n.len + 1))).obj (0 : Fin (n.len + 1))) (𝟭 _))
    have hs : s ⋙ ChainCat.map (labelIncl C x) b = (G.obj 0).of :=
      CategoryTheory.Functor.ext (fun v => (hi v).symm) fun _ _ _ => rfl
    refine Eq.trans (congrArg (fun X => (Functor.const (Fin (n.len + 1))).obj (Core.mk X)) hs) ?_
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ?_
    change 𝟙 (G.obj 0) = 𝟙 _ ≫ G.map (𝟙 0) ≫ 𝟙 _
    simp

/-- **Every path component of a level with labelled vertices has one labelled chain.** -/
theorem bijective_mapπ₀_labelledChains :
    Function.Bijective (SSet.mapπ₀ (((labelledChains C x g hg).app (op a)).app (op b))) := by
  exact (@isWeakEquivalence_hoPullback_lift_of_fibration_fst _ _ _ _ _ _ _ _
    (fibration_levelVertices a b) (isPullback_labelChains a b hg)).bijective_mapπ₀

end Fibres

/-! ### The labelled chain of a point -/

section Strict

variable {x : Fin 2 → C} {g : LabelMap C} (hg : g.IsAt x) {a b : SimplexCategory}

/-- The labelled chain in the path component of a point. -/
noncomputable def strictForm (p : (((labelledSpace C g).obj (op a)).obj (op b)) _⦋0⦌) :
    Fin (a.len + 1) ⥤ ChainCat (labelCat C x) b :=
  π₀DiscreteEquiv _ ((Equiv.ofBijective _ (bijective_mapπ₀_labelledChains a b hg)).symm
    (SSet.π₀.mk p))

/-- The labelled chain of a point lies in its path component. -/
theorem π₀_mk_strictForm (p : (((labelledSpace C g).obj (op a)).obj (op b)) _⦋0⦌) :
    SSet.π₀.mk ((((labelledChains C x g hg).app (op a)).app (op b)).app (op ⦋0⦌)
      (strictForm hg p)) = SSet.π₀.mk p :=
  (SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (((labelledChains C x g hg).app (op a)).app (op b)))
      ((π₀DiscreteEquiv _).symm_apply_apply _)).trans (Equiv.ofBijective_apply_symm_apply _ _ _))

/-- A labelled chain in the path component of a point is its labelled chain. -/
theorem strictForm_eq {p : (((labelledSpace C g).obj (op a)).obj (op b)) _⦋0⦌}
    {F : Fin (a.len + 1) ⥤ ChainCat (labelCat C x) b}
    (h : SSet.π₀.mk ((((labelledChains C x g hg).app (op a)).app (op b)).app (op ⦋0⦌) F) =
      SSet.π₀.mk p) : strictForm hg p = F := by
  refine congrArg (π₀DiscreteEquiv _) ((bijective_mapπ₀_labelledChains a b hg).1
    (a₁ := SSet.π₀.mk (X := discrete.obj _) (strictForm hg p))
    (a₂ := SSet.π₀.mk (X := discrete.obj _) F) ?_)
  exact (SSet.mapπ₀_mk _ _).trans ((π₀_mk_strictForm hg p).trans
    (h.symm.trans (SSet.mapπ₀_mk _ _).symm))

/-- Changing the first index reindexes the labelled chain. -/
theorem strictForm_map {a' : SimplexCategory} (φ : a' ⟶ a)
    (p : (((labelledSpace C g).obj (op a)).obj (op b)) _⦋0⦌) :
    strictForm hg ((((labelledSpace C g).map φ.op).app (op b)).app (op ⦋0⦌) p) =
      (restrictChain (ChainCat (labelCat C x) b) φ).obj (strictForm hg p) := by
  refine strictForm_eq hg ?_
  have h := congrArg (SSet.mapπ₀ (((labelledSpace C g).map φ.op).app (op b)))
    (π₀_mk_strictForm hg p)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans (congrArg SSet.π₀.mk ?_) h
  exact congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (strictForm hg p))
    (congrArg (fun t => t.app (op b)) ((labelledChains C x g hg).naturality φ.op))

/-- Changing the second index restricts the chains. -/
theorem strictForm_obj_map {b' : SimplexCategory} (θ : b' ⟶ b)
    (p : (((labelledSpace C g).obj (op a)).obj (op b)) _⦋0⦌) :
    strictForm hg ((((labelledSpace C g).obj (op a)).map θ.op).app (op ⦋0⦌) p) =
      strictForm hg p ⋙ ChainCat.restrict (labelCat C x) θ := by
  refine strictForm_eq hg ?_
  have h := congrArg (SSet.mapπ₀ (((labelledSpace C g).obj (op a)).map θ.op))
    (π₀_mk_strictForm hg p)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans (congrArg SSet.π₀.mk ?_) h
  exact congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (strictForm hg p))
    (((labelledChains C x g hg).app (op a)).naturality θ.op)

/-- A 2-morphism gives a chain of length one between the labelled chains of its ends. -/
theorem exists_chain_of_arrow (u : HoArrow ((labelledSpace C g) _⦋1⦌)) :
    ∃ c : ComposableArrows (ChainCat (labelCat C x) ⦋1⦌) 1,
      c ⋙ ChainCat.restrict _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) =
          strictForm hg (a := ⦋1⦌) (b := ⦋0⦌) u.src ∧
        c ⋙ ChainCat.restrict _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) =
          strictForm hg (a := ⦋1⦌) (b := ⦋0⦌) u.tgt := by
  obtain ⟨p, q, u⟩ := u
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
  let e := (hoPullback.fst _ _).app (op ⦋0⦌) z
  have h := hoPullback.π₀_mk_app_fst_eq _ _ z
  have hconst : ∀ {K : SSet.{0}} (y : K _⦋0⦌) (v : (Δ[0] : SSet.{0}) _⦋0⦌),
      (SSet.const y : Δ[0] ⟶ K).app (op ⦋0⦌) v = y := fun {K} y v =>
    (congrArg (fun θ => K.map (Quiver.Hom.op θ) y)
      (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ (𝟙 _))).trans
      (Functor.map_id_apply K _ y)
  have key : ∀ {k : SimplexCategory} {y y' : (((labelledSpace C g) _⦋1⦌).obj (op k)) _⦋0⦌},
      SSet.π₀.mk y = SSet.π₀.mk y' → strictForm hg y = strictForm hg y' :=
    fun h => strictForm_eq hg ((π₀_mk_strictForm hg _).trans h.symm)
  refine ⟨strictForm hg (a := ⦋1⦌) (b := ⦋1⦌) e, ?_, ?_⟩
  · refine (strictForm_obj_map hg (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) e).symm.trans (key ?_)
    have h' := congrArg (SSet.mapπ₀ (CartesianMonoidalCategory.fst _ _)) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    exact h'.trans (congrArg SSet.π₀.mk (hconst p ((hoPullback.snd _ _).app (op ⦋0⦌) z)))
  · refine (strictForm_obj_map hg (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) e).symm.trans (key ?_)
    have h' := congrArg (SSet.mapπ₀ (CartesianMonoidalCategory.snd _ _)) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    exact h'.trans (congrArg SSet.π₀.mk (hconst q ((hoPullback.snd _ _).app (op ⦋0⦌) z)))

end Strict

/-! ### Inequalities -/

section Order

variable {D : OrderedCat}

/-- A chain of length one compares its two restrictions. -/
theorem le_of_restrict_eq {X Y : D} {m m' : X ⟶ Y} {c : ComposableArrows (ChainCat D ⦋1⦌) 1}
    (h : c ⋙ ChainCat.restrict D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = chainEdge m)
    (h' : c ⋙ ChainCat.restrict D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = chainEdge m') : m ≤ m' := by
  obtain ⟨⟨X'⟩, ⟨Y'⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective c
  obtain rfl : X' = X := congrArg ChainCat.obj (Functor.congr_obj h 0)
  obtain rfl : Y' = Y := congrArg ChainCat.obj (Functor.congr_obj h 1)
  have key : ∀ (t : Fin 2) (k : X' ⟶ Y'),
      (ComposableArrows.mk₁ f ⋙ ChainCat.restrict D (SimplexCategory.const ⦋0⦌ ⦋1⦌ t) :
        ComposableArrows (ChainCat D ⦋0⦌) 1) = chainEdge k → entries f t = k := fun t k e =>
    congrArg (entries · 0) ((Functor.congr_hom e (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
  rw [← key 0 m h, ← key 1 m' h']
  exact (entries f).mono (Fin.zero_le _)

/-- Chains of length one in both directions have equal ends. -/
theorem eq_of_restrict_eq {P Q : ComposableArrows (ChainCat D ⦋0⦌) 1}
    {c c' : ComposableArrows (ChainCat D ⦋1⦌) 1}
    (h₀ : c ⋙ ChainCat.restrict D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = P)
    (h₁ : c ⋙ ChainCat.restrict D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = Q)
    (k₀ : c' ⋙ ChainCat.restrict D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = Q)
    (k₁ : c' ⋙ ChainCat.restrict D (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) = P) : P = Q := by
  obtain ⟨⟨X⟩, ⟨Y⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective P
  obtain ⟨⟨X'⟩, ⟨Y'⟩, f', rfl⟩ := ComposableArrows.mk₁_surjective Q
  obtain rfl : X = X' := (congrArg ChainCat.obj (Functor.congr_obj h₀ 0)).symm.trans
    (congrArg ChainCat.obj (Functor.congr_obj h₁ 0))
  obtain rfl : Y = Y' := (congrArg ChainCat.obj (Functor.congr_obj h₀ 1)).symm.trans
    (congrArg ChainCat.obj (Functor.congr_obj h₁ 1))
  obtain ⟨m, rfl⟩ : ∃ m : X ⟶ Y, (singleChain D).map m = f := (singleChain D).map_surjective f
  obtain ⟨m', rfl⟩ : ∃ m : X ⟶ Y, (singleChain D).map m = f' := (singleChain D).map_surjective f'
  obtain rfl : m = m' := le_antisymm (le_of_restrict_eq h₀ h₁) (le_of_restrict_eq k₀ k₁)
  rfl

/-- A restriction to an edge is the arrow between its vertices. -/
theorem restrictChain_eq_mk₁ {E : Type} [Category.{0} E] {n : SimplexCategory} (φ : ⦋1⦌ ⟶ n)
    (F : Fin (n.len + 1) ⥤ E) {i j : Fin (n.len + 1)} (h : i ≤ j) (h₀ : φ.toOrderHom 0 = i)
    (h₁ : φ.toOrderHom 1 = j) :
    (restrictChain E φ).obj F = ComposableArrows.mk₁ (F.map (homOfLE h)) := by
  subst h₀ h₁
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Arrows equal as functors have equal composites. -/
theorem mk₁_comp_congr {E : Type} [Category.{0} E] {X Y Z X' Y' Z' : E} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (hf : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f')
    (hg : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g') :
    ComposableArrows.mk₁ (f ≫ g) = ComposableArrows.mk₁ (f' ≫ g') := by
  obtain rfl : X = X' := Functor.congr_obj hf 0
  obtain rfl : Y = Y' := Functor.congr_obj hf 1
  obtain rfl : Z = Z' := Functor.congr_obj hg 1
  obtain rfl : f = f' := (Functor.congr_hom hf (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : g = g' := (Functor.congr_hom hg (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  rfl

/-- The identities of equal objects are equal arrows. -/
theorem mk₁_id_congr {E : Type} [Category.{0} E] {X X' : E} (h : X = X') :
    ComposableArrows.mk₁ (𝟙 X) = ComposableArrows.mk₁ (𝟙 X') := by
  subst h
  rfl

end Order

/-! ### Adjoint pairs -/

section Adjoint

variable {x : Fin 2 → C} {g : LabelMap C} (hg : g.IsAt x)

/-- Isomorphic 1-morphisms have one labelled chain. -/
theorem strictForm_eq_of_isIso {u : HoArrow ((labelledSpace C g) _⦋1⦌)} (h : u.IsIso) :
    strictForm hg (a := ⦋1⦌) (b := ⦋0⦌) u.src = strictForm hg (a := ⦋1⦌) (b := ⦋0⦌) u.tgt := by
  obtain ⟨⟨v, hv⟩, -⟩ := h
  obtain ⟨h₁, -, h₂⟩ := hv.endpoints
  obtain ⟨c, c₀, c₁⟩ := exists_chain_of_arrow hg u
  obtain ⟨d, d₀, d₁⟩ := exists_chain_of_arrow hg v
  exact eq_of_restrict_eq c₀ c₁ (d₀.trans (congrArg (strictForm hg) h₁.symm))
    (d₁.trans (congrArg (strictForm hg) h₂.symm))

/-- **An adjoint pair of labelled arrows satisfies the inequalities of an adjunction.** -/
theorem le_of_isAdjointPair_labelledSpace {p q : Fin 2} {l : x p ⟶ x q} {r : x q ⟶ x p}
    {L R : (((labelledSpace C g) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (hL : SSet.π₀.mk ((((labelledChains C x g hg).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (chainEdge (D := labelCat C x) (x := p) (y := q) (InducedCategory.homMk l))) = SSet.π₀.mk L)
    (hR : SSet.π₀.mk ((((labelledChains C x g hg).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (chainEdge (D := labelCat C x) (x := q) (y := p) (InducedCategory.homMk r))) = SSet.π₀.mk R)
    (h : AdmitsAdjoints.IsAdjointPair (labelledSpace C g) L R) :
    𝟙 (x p) ≤ l ≫ r ∧ r ≫ l ≤ 𝟙 (x q) := by
  obtain ⟨ω, ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hTs, hTt, hT, -, hη₀, hη₁, hε₀, hε₁, -⟩,
    ⟨e₁, he₁, he₁s, he₁t⟩, ⟨e₂, he₂, he₂s, he₂t⟩⟩ := h
  let F : Fin 5 ⥤ ChainCat (labelCat C x) ⦋0⦌ := strictForm hg (a := ⦋4⦌) (b := ⦋0⦌) ω
  let A : (((labelledSpace C g) _⦋1⦌) _⦋0⦌) _⦋0⦌ →
      ComposableArrows (ChainCat (labelCat C x) ⦋0⦌) 1 :=
    fun y => strictForm hg y
  have edge : ∀ (i j : Fin 5) (hij : i ≤ j),
      A (edgeOf (labelledSpace C g) ω i j) = ComposableArrows.mk₁ (F.map (homOfLE hij)) :=
    fun i j hij => (strictForm_map hg _ ω).trans
      (restrictChain_eq_mk₁ _ F hij rfl (sup_eq_right.2 hij))
  have h12 : ComposableArrows.mk₁ (F.map (homOfLE (show (1 : Fin 5) ≤ 2 by decide))) =
      chainEdge (D := labelCat C x) (x := p) (y := q) (InducedCategory.homMk l) :=
    (edge 1 2 _).symm.trans ((congrArg A he₁t.symm).trans
      ((strictForm_eq_of_isIso hg he₁).symm.trans
        ((congrArg A he₁s).trans (strictForm_eq hg hL))))
  have h23 : ComposableArrows.mk₁ (F.map (homOfLE (show (2 : Fin 5) ≤ 3 by decide))) =
      chainEdge (D := labelCat C x) (x := q) (y := p) (InducedCategory.homMk r) :=
    (edge 2 3 _).symm.trans ((congrArg A he₂t.symm).trans
      ((strictForm_eq_of_isIso hg he₂).symm.trans
        ((congrArg A he₂s).trans (strictForm_eq hg hR))))
  obtain ⟨hT₁, -, hT₃⟩ := hT.endpoints
  obtain ⟨c, hc₀, hc₁⟩ := exists_chain_of_arrow hg (T.map ((labelledSpace C g).δ 2))
  obtain ⟨d, hd₀, hd₁⟩ := exists_chain_of_arrow hg (T'.map ((labelledSpace C g).δ 2))
  let δ₂ := (((labelledSpace C g).δ (2 : Fin 3)).app (op ⦋0⦌)).app (op ⦋0⦌)
  have hopp : A (δ₂ T.src) = A (δ₂ T.tgt) :=
    eq_of_restrict_eq hc₀ hc₁ (hd₀.trans (congrArg (fun t => A (δ₂ t)) hT₁.symm))
      (hd₁.trans (congrArg (fun t => A (δ₂ t)) hT₃.symm))
  have face : ∀ φ : ⦋2⦌ ⟶ ⦋4⦌, ∀ (i j : Fin 5) (hij : i ≤ j),
      (SimplexCategory.δ 2 ≫ φ).toOrderHom 0 = i → (SimplexCategory.δ 2 ≫ φ).toOrderHom 1 = j →
      A (δ₂ ((((labelledSpace C g).map φ.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω)) =
        ComposableArrows.mk₁ (F.map (homOfLE hij)) := fun φ i j hij h₀ h₁ =>
    ((strictForm_map hg _ _).trans
      (congrArg (restrictChain (ChainCat (labelCat C x) ⦋0⦌) _).obj (strictForm_map hg φ ω))).trans
      (restrictChain_eq_mk₁ (SimplexCategory.δ 2 ≫ φ) F hij h₀ h₁)
  have h01 : ComposableArrows.mk₁ (F.map (homOfLE (show (0 : Fin 5) ≤ 1 by decide))) =
      chainEdge (D := labelCat C x) (x := q) (y := p) (InducedCategory.homMk r) :=
    ((face _ 0 1 _ rfl rfl).symm.trans
      (((congrArg (fun t => A (δ₂ t)) hTs).symm.trans
        (hopp.trans (congrArg (fun t => A (δ₂ t)) hTt))).trans (face _ 2 3 _ rfl rfl))).trans h23
  have h13 : ComposableArrows.mk₁ (F.map (homOfLE (show (1 : Fin 5) ≤ 3 by decide))) =
      chainEdge (D := labelCat C x) (x := p) (y := p) (InducedCategory.homMk (l ≫ r)) :=
    (congrArg ComposableArrows.mk₁ (F.map_comp (homOfLE (show (1 : Fin 5) ≤ 2 by decide))
      (homOfLE (show (2 : Fin 5) ≤ 3 by decide)))).trans ((mk₁_comp_congr h12 h23).trans rfl)
  have h02 : ComposableArrows.mk₁ (F.map (homOfLE (show (0 : Fin 5) ≤ 2 by decide))) =
      chainEdge (D := labelCat C x) (x := q) (y := q) (InducedCategory.homMk (r ≫ l)) :=
    (congrArg ComposableArrows.mk₁ (F.map_comp (homOfLE (show (0 : Fin 5) ≤ 1 by decide))
      (homOfLE (show (1 : Fin 5) ≤ 2 by decide)))).trans ((mk₁_comp_congr h01 h12).trans rfl)
  have h11 : ComposableArrows.mk₁ (F.map (homOfLE (le_refl (1 : Fin 5)))) =
      chainEdge (D := labelCat C x) (x := p) (y := p) (InducedCategory.homMk (𝟙 (x p))) :=
    (congrArg ComposableArrows.mk₁ (F.map_id 1)).trans
      ((mk₁_id_congr (Functor.congr_obj h12 0)).trans rfl)
  have h22 : ComposableArrows.mk₁ (F.map (homOfLE (le_refl (2 : Fin 5)))) =
      chainEdge (D := labelCat C x) (x := q) (y := q) (InducedCategory.homMk (𝟙 (x q))) :=
    (congrArg ComposableArrows.mk₁ (F.map_id 2)).trans
      ((mk₁_id_congr (Functor.congr_obj h12 1)).trans rfl)
  obtain ⟨u, hu₀, hu₁⟩ := exists_chain_of_arrow hg η
  obtain ⟨v, hv₀, hv₁⟩ := exists_chain_of_arrow hg ε
  exact ⟨le_of_restrict_eq (D := labelCat C x) (X := p) (Y := p)
      (hu₀.trans ((congrArg A hη₀).trans ((edge 1 1 le_rfl).trans h11)))
      (hu₁.trans ((congrArg A hη₁).trans ((edge 1 3 (by decide)).trans h13))),
    le_of_restrict_eq (D := labelCat C x) (X := q) (Y := q)
      (hv₀.trans ((congrArg A hε₀).trans ((edge 0 2 (by decide)).trans h02)))
      (hv₁.trans ((congrArg A hε₁).trans ((edge 2 2 le_rfl).trans h22)))⟩

end Adjoint

/-! ### Right adjoint classes of arrows -/

/-- Arrows in one path component give labelled arrows in one path component. -/
theorem π₀_mk_labelledArrow_congr {X : NUpleSimplicialSpace.{0} 2}
    (y : Fin 2 → ((truncation 1 1).obj X).Obj) (i j : Fin 2)
    {f f' : (((truncation 1 1).obj X).homSpace (y i) (y j)).Obj}
    (h : (SSet.π₀.mk f : SSet.π₀ (mapSpace ((truncation 1 1).obj X).zeroSlice
      (((truncation 1 1).obj X).objZero (y i)) (((truncation 1 1).obj X).objZero (y j)))) =
        SSet.π₀.mk f') :
    SSet.π₀.mk (labelledArrow X y i j f) = SSet.π₀.mk (labelledArrow X y i j f') := by
  unfold labelledArrow
  exact (SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ _))

variable {a b : C}

/-- An arrow in the class of a morphism is in the path component of its arrow. -/
theorem π₀_mk_eq_truncArrow {m : a ⟶ b}
    {f : (((truncation 1 1).obj (orderedNerve.obj C)).homSpace (truncPoint a) (truncPoint b)).Obj}
    (h : hoCat.homMk f = (orderedHoFunctor C).map m) :
    (SSet.π₀.mk f : SSet.π₀ (mapSpace ((truncation 1 1).obj (orderedNerve.obj C)).zeroSlice
      (((truncation 1 1).obj (orderedNerve.obj C)).objZero (truncPoint a))
      (((truncation 1 1).obj (orderedNerve.obj C)).objZero (truncPoint b)))) =
      SSet.π₀.mk (truncArrow m) :=
  hoCat.π₀_mk_eq_of_homMk_eq (X := (truncation 1 1).obj (orderedNerve.obj C))
    (isSegalSpace_classification (ChainCat C ⦋0⦌)) (h.trans (homMk_truncArrow m).symm)

/-- **Only the adjunctions of the order are adjunctions in the ordered nerve.** -/
theorem le_of_isRightAdjointHom {l : a ⟶ b} {r : b ⟶ a}
    (h : IsRightAdjointHom (orderedNerve.obj C) ((orderedHoFunctor C).map l)
      ((orderedHoFunctor C).map r)) : 𝟙 a ≤ l ≫ r ∧ r ≫ l ≤ 𝟙 b := by
  obtain ⟨l', r', hl, hr, hA⟩ := h
  exact le_of_isAdjointPair_labelledSpace (labelPoints_isAt a b)
    (p := (0 : Fin 2)) (q := (1 : Fin 2))
    (l := l) (r := r)
    ((congrArg SSet.π₀.mk (labelledArrow_truncArrow_zero_one l)).symm.trans
      (π₀_mk_labelledArrow_congr ![truncPoint a, truncPoint b] 0 1 (π₀_mk_eq_truncArrow hl)).symm)
    ((congrArg SSet.π₀.mk (labelledArrow_truncArrow_one_zero r)).symm.trans
      (π₀_mk_labelledArrow_congr ![truncPoint a, truncPoint b] 1 0 (π₀_mk_eq_truncArrow hr)).symm)
    hA

end CobordismProgram.HalfDualizableTarget
