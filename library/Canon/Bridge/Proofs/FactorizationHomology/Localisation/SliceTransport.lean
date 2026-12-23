/-
Cocones glued from cocones on a deformable sieve of maps to a fixed object.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DeformationTransport

/-!
# Cocones glued from local cocones

Let sets of maps to `M` be given which are closed under composition on the left and into which
every compact family of maps is moved by a deformation that keeps them.  Cocones with actions of
paths on the maps of each set, compared on the common maps, extend to a cocone with an action on
all maps to `M`, and maps of such cocones are determined at the maps of the sets.

## Main definitions and results

* `DiskFunctor.SieveCover`: the sets and their deformations.
* `DiskFunctor.LocalCocones`: the cocones on the sets and their comparisons.
* `DiskFunctor.LocalCocones.pathCocone`, `legIso`: the glued cocone, which restricts to them.
* `exists_iso`: isomorphisms of cocones are seen on
  the sets.
-/

open CategoryTheory unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe uI w vE uE v u vC uC

section Points

variable {X : Type*} [TopologicalSpace X] {ι : Type w} {U : ι → Set X}

/-- Conjugates of the two sides of a commuting square of paths agree. -/
theorem quotient_conj {x y p q r s : X} (a : Path.Homotopic.Quotient x p)
    (b : Path.Homotopic.Quotient y q) (γ : Path.Homotopic.Quotient x y)
    (a₁ : Path.Homotopic.Quotient x r) (b₁ : Path.Homotopic.Quotient y s)
    (β : Path.Homotopic.Quotient r s) (h : γ.trans b₁ = a₁.trans β) :
    (a.symm.trans (γ.trans b)).trans (b.symm.trans b₁) = (a.symm.trans a₁).trans β := by
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc b b.symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans, h]

/-- A path followed by the image of a conjugate is the image of the conjugated path. -/
theorem trans_map_conj {Y : Type*} [TopologicalSpace Y] (g : C(Y, X)) {x y z : Y}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient x z) :
    (a.map g).trans ((a.symm.trans b).map g) = b.map g := by
  induction a, b using Path.Homotopic.Quotient.ind₂ with | mk a b =>
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, Path.map_trans, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem map_trans_quotient {Y : Type*} [TopologicalSpace Y] (g : C(Y, X)) {x y z : Y}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z) :
    (a.trans b).map g = (a.map g).trans (b.map g) :=
  (FundamentalGroupoid.map g).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) a b

namespace DeformationCover

variable (D : DeformationCover U)

theorem exists_pick (x : X) : ∃ μ i, D.stop μ x ∈ U i := by
  obtain ⟨μ, i, h⟩ := D.exists_deform PUnit (ContinuousMap.const PUnit x)
  exact ⟨μ, i, h PUnit.unit⟩

/-- A point of a member to which a point is deformed. -/
def pick (x : X) : CoverPoints U :=
  ⟨(D.exists_pick x).choose_spec.choose, D.stop (D.exists_pick x).choose x,
    (D.exists_pick x).choose_spec.choose_spec⟩

/-- The track to the chosen point. -/
def pickPath (x : X) : Path x (D.pick x).pt :=
  D.track (D.exists_pick x).choose x

/-- The morphism between chosen points that a path gives. -/
def pickHom {x y : X} (γ : Path x y) : D.pick x ⟶ D.pick y :=
  InducedCategory.homMk ((Path.Homotopic.Quotient.mk (D.pickPath x)).symm.trans
    ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (D.pickPath y))))

theorem pickHom_congr {x y : X} {γ γ' : Path x y} (h : Path.Homotopic γ γ') :
    D.pickHom γ = D.pickHom γ' := by
  rw [pickHom, Path.Homotopic.Quotient.eq.2 h]
  rfl

theorem pickHom_refl (x : X) : D.pickHom (Path.refl x) = 𝟙 (D.pick x) := by
  refine InducedCategory.hom_ext ?_
  simp only [pickHom, InducedCategory.homMk_hom, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]
  rfl

theorem pickHom_trans {x y z : X} (γ : Path x y) (δ : Path y z) :
    D.pickHom (γ.trans δ) = D.pickHom γ ≫ D.pickHom δ := by
  refine InducedCategory.hom_ext ?_
  simp only [pickHom, InducedCategory.homMk_hom, InducedCategory.comp_hom,
    FundamentalGroupoid.comp_eq, Path.Homotopic.Quotient.mk_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (D.pickPath y)),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- A point of a member is isomorphic to its chosen point. -/
def pickIso (p : CoverPoints U) : p ≅ D.pick p.pt where
  hom := CoverPoints.pathHom (D.pickPath p.pt)
  inv := CoverPoints.pathHom (D.pickPath p.pt).symm
  hom_inv_id := InducedCategory.hom_ext (by simp [FundamentalGroupoid.comp_eq]; rfl)
  inv_hom_id := InducedCategory.hom_ext (by simp [FundamentalGroupoid.comp_eq]; rfl)

theorem pathHom_comp_pickIso {p q : CoverPoints U} (γ : Path p.pt q.pt) :
    CoverPoints.pathHom γ ≫ (D.pickIso q).hom = (D.pickIso p).hom ≫ D.pickHom γ := by
  refine InducedCategory.hom_ext ?_
  simp only [pickHom, pickIso, InducedCategory.homMk_hom, InducedCategory.comp_hom,
    FundamentalGroupoid.comp_eq]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

end DeformationCover

end Points

namespace DiskFunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C}
  {E : Type uE} [Category.{vE} E] {ι : Type w}

variable (P M) in
/-- Sets of maps to `M`, closed under composition on the left, with deformations that keep them
and move every compact family of maps into one of them. -/
structure SieveCover (ι : Type w) where
  /-- The maps of a member. -/
  mem : ∀ D : {D : C // P D}, ι → Set (D.1 ⟶ M)
  comp_mem : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) {i : ι} {f' : D'.1 ⟶ M},
    f' ∈ mem D' i → a ≫ f' ∈ mem D i
  /-- The deformations. -/
  cover : ∀ D, DeformationCover.{w, vC, uI} (mem D)

variable (F E) in
/-- Cocones with actions of paths on the maps of the members, compared on the common maps. -/
structure LocalCocones (S : SieveCover P M ι) where
  /-- The legs, their actions and their comparisons. -/
  sys : ∀ D, LocalSystems (F.obj D ⥤ E) (S.mem D)
  /-- The comparison at a factorisation. -/
  cell : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (i : ι) (f' : D'.1 ⟶ M)
    (h' : f' ∈ S.mem D' i) (f : D.1 ⟶ M) (h : f ∈ S.mem D i), a ≫ f' = f →
    (((sys D).sys i).obj ⟨⟨f, h⟩⟩ ≅ (F.map D D').obj ⟨a⟩ ⋙ ((sys D').sys i).obj ⟨⟨f', h'⟩⟩)
  cell_comp : ∀ {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1)
    (c : D.1 ⟶ D''.1) (i : ι) (f'' : D''.1 ⟶ M) (h₂ : f'' ∈ S.mem D'' i) (f' : D'.1 ⟶ M)
    (h₁ : f' ∈ S.mem D' i) (f : D.1 ⟶ M) (h₀ : f ∈ S.mem D i) (hc : a ≫ b = c)
    (w' : b ≫ f'' = f') (w : a ≫ f' = f) (w'' : c ≫ f'' = f) (x : F.obj D),
    (cell a i f' h₁ f h₀ w).hom.app x ≫
        (cell b i f'' h₂ f' h₁ w').hom.app (((F.map D D').obj ⟨a⟩).obj x) =
      (cell c i f'' h₂ f h₀ w'').hom.app x ≫
        (((sys D'').sys i).obj ⟨⟨f'', h₂⟩⟩).map ((F.mapComp a b c hc).hom.app x)
  cell_compare : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (i j : ι) (f' : D'.1 ⟶ M)
    (hi' : f' ∈ S.mem D' i) (hj' : f' ∈ S.mem D' j) (f : D.1 ⟶ M) (hi : f ∈ S.mem D i)
    (hj : f ∈ S.mem D j) (w : a ≫ f' = f),
    (sys D).compare i j f hi hj ≫ (cell a j f' hj' f hj w).hom =
      (cell a i f' hi' f hi w).hom ≫
        Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) ((sys D').compare i j f' hi' hj')
  cell_move : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (i : ι) {f' g' : D'.1 ⟶ M}
    (γ : Path f' g') (hf' : f' ∈ S.mem D' i) (hg' : g' ∈ S.mem D' i)
    (hγ : ∀ t, γ t ∈ S.mem D' i) {f g : D.1 ⟶ M} (hf : f ∈ S.mem D i) (hg : g ∈ S.mem D i)
    (w : a ≫ f' = f) (w' : a ≫ g' = g) (h : ∀ t, pathPrecomp hC a γ w w' t ∈ S.mem D i),
    (sys D).move i (pathPrecomp hC a γ w w') hf hg h ≫ (cell a i g' hg' g hg w').hom =
      (cell a i f' hf' f hf w).hom ≫
        Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) ((sys D').move i γ hf' hg' hγ)
  cell_act : ∀ {D D' : {D : C // P D}} {a a' : D.1 ⟶ D'.1} (α : Path a a') (i : ι)
    (f' : D'.1 ⟶ M) (h' : f' ∈ S.mem D' i) {f g : D.1 ⟶ M} (hf : f ∈ S.mem D i)
    (hg : g ∈ S.mem D i) (w : a ≫ f' = f) (w' : a' ≫ f' = g)
    (h : ∀ t, pathPostcomp hC α f' w w' t ∈ S.mem D i),
    (sys D).move i (pathPostcomp hC α f' w w') hf hg h ≫ (cell a' i f' h' g hg w').hom =
      (cell a i f' h' f hf w).hom ≫ Functor.whiskerRight
        ((F.map D D').map (X := ⟨a⟩) (Y := ⟨a'⟩) (Path.Homotopic.Quotient.mk α))
          (((sys D').sys i).obj ⟨⟨f', h'⟩⟩)

namespace SieveCover

variable (S : SieveCover P M ι)

/-- Composition with a morphism on the left, on the points of the members. -/
def pull {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) :
    CoverPoints (S.mem D') ⥤ CoverPoints (S.mem D) where
  obj p := ⟨p.idx, a ≫ p.pt, S.comp_mem a p.mem⟩
  map f := InducedCategory.homMk ((FundamentalGroupoid.map (⟨fun e => a ≫ e,
    (hC _ _ _).comp (continuous_const.prodMk continuous_id)⟩ : C(D'.1 ⟶ M, D.1 ⟶ M))).map f.hom)
  map_id p := InducedCategory.hom_ext ((inducedFunctor _ ⋙ FundamentalGroupoid.map (⟨fun e =>
    a ≫ e, (hC _ _ _).comp (continuous_const.prodMk continuous_id)⟩ :
      C(D'.1 ⟶ M, D.1 ⟶ M))).map_id p)
  map_comp f g := InducedCategory.hom_ext ((inducedFunctor _ ⋙ FundamentalGroupoid.map (⟨fun e =>
    a ≫ e, (hC _ _ _).comp (continuous_const.prodMk continuous_id)⟩ :
      C(D'.1 ⟶ M, D.1 ⟶ M))).map_comp f g)

theorem pull_map_pathHom {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) {p q : CoverPoints (S.mem D')}
    (γ : Path p.pt q.pt) : (S.pull (hC := hC) a).map (CoverPoints.pathHom γ) =
      CoverPoints.pathHom (pathPrecomp hC a γ rfl rfl) :=
  rfl

/-- The path from a map to the composite with the deformed map. -/
def cellPath {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (w : a ≫ f' = f) : Path ((S.cover D).pick f).pt (a ≫ ((S.cover D').pick f').pt) :=
  ((S.cover D).pickPath f).symm.trans (pathPrecomp hC a ((S.cover D').pickPath f') w rfl)

/-- The morphism from the deformed map to the composite with the deformed map. -/
def cellHom {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (w : a ≫ f' = f) :
    (S.cover D).pick f ⟶ (S.pull (hC := hC) a).obj ((S.cover D').pick f') :=
  CoverPoints.pathHom (S.cellPath (hC := hC) a f' w)

instance {D : {D : C // P D}} {p q : CoverPoints (S.mem D)} (f : p ⟶ q) : IsIso f :=
  have : IsIso ((inducedFunctor _).map f) := inferInstance
  isIso_of_fully_faithful (inducedFunctor _) f

theorem pickHom_comp_cellHom {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) {f' g' : D'.1 ⟶ M}
    (γ : Path f' g') {f g : D.1 ⟶ M} (w : a ≫ f' = f) (w' : a ≫ g' = g) :
    (S.cover D).pickHom (pathPrecomp hC a γ w w') ≫ S.cellHom (hC := hC) a g' w' =
      S.cellHom (hC := hC) a f' w ≫ (S.pull (hC := hC) a).map ((S.cover D').pickHom γ) := by
  subst w w'
  refine InducedCategory.hom_ext ?_
  let pre : C(D'.1 ⟶ M, D.1 ⟶ M) :=
    ⟨fun e => a ≫ e, (hC _ _ _).comp (continuous_const.prodMk continuous_id)⟩
  refine quotient_conj (Path.Homotopic.Quotient.mk ((S.cover D).pickPath (a ≫ f')))
    (Path.Homotopic.Quotient.mk ((S.cover D).pickPath (a ≫ g')))
    (Path.Homotopic.Quotient.mk (pathPrecomp hC a γ rfl rfl))
    (Path.Homotopic.Quotient.mk (pathPrecomp hC a ((S.cover D').pickPath f') rfl rfl))
    (Path.Homotopic.Quotient.mk (pathPrecomp hC a ((S.cover D').pickPath g') rfl rfl))
    (((Path.Homotopic.Quotient.mk ((S.cover D').pickPath f')).symm.trans
      ((Path.Homotopic.Quotient.mk γ).trans
        (Path.Homotopic.Quotient.mk ((S.cover D').pickPath g')))).map pre) ?_
  exact ((map_trans_quotient pre _ _).symm.trans (trans_map_conj pre
    (Path.Homotopic.Quotient.mk ((S.cover D').pickPath f'))
    ((Path.Homotopic.Quotient.mk γ).trans
      (Path.Homotopic.Quotient.mk ((S.cover D').pickPath g')))).symm)

theorem pickHom_postcomp_comp_cellHom {D D' : {D : C // P D}} {a a' : D.1 ⟶ D'.1}
    (α : Path a a') (f' : D'.1 ⟶ M) {f g : D.1 ⟶ M} (w : a ≫ f' = f) (w' : a' ≫ f' = g) :
    (S.cover D).pickHom (pathPostcomp hC α f' w w') ≫ S.cellHom (hC := hC) a' f' w' =
      S.cellHom (hC := hC) a f' w ≫
        CoverPoints.pathHom (p := (S.pull (hC := hC) a).obj ((S.cover D').pick f'))
          (q := (S.pull (hC := hC) a').obj ((S.cover D').pick f'))
          (pathPostcomp hC α ((S.cover D').pick f').pt rfl rfl) := by
  subst w w'
  refine InducedCategory.hom_ext ?_
  refine quotient_conj (Path.Homotopic.Quotient.mk ((S.cover D).pickPath (a ≫ f')))
    (Path.Homotopic.Quotient.mk ((S.cover D).pickPath (a' ≫ f')))
    (Path.Homotopic.Quotient.mk (pathPostcomp hC α f' rfl rfl))
    (Path.Homotopic.Quotient.mk (pathPrecomp hC a ((S.cover D').pickPath f') rfl rfl))
    (Path.Homotopic.Quotient.mk (pathPrecomp hC a' ((S.cover D').pickPath f') rfl rfl))
    (Path.Homotopic.Quotient.mk (pathPostcomp hC α ((S.cover D').pick f').pt rfl rfl)) ?_
  refine quotient_square (⟨fun z => α z.1 ≫ (S.cover D').pickPath f' z.2,
      (hC _ _ _).comp ((α.continuous.comp continuous_fst).prodMk
        (((S.cover D').pickPath f').continuous.comp continuous_snd))⟩ : C(I × I, D.1 ⟶ M))
      _ _ _ _ (fun t => ?_) (fun t => ?_)
      (fun t => ?_) fun t => ?_
  · simp [pathPostcomp_apply]
  · simp [pathPrecomp_apply]
  · simp [pathPrecomp_apply]
  · simp [pathPostcomp_apply]

end SieveCover

namespace LocalCocones

/-- A commuting square with two isomorphisms, turned round. -/
theorem inv_square {A : Type*} [Category A] {a b a' b' : A} (P : a ≅ b) (Q : a' ≅ b')
    {x : b ⟶ b'} {y : a ⟶ a'} (h : P.hom ≫ x = y ≫ Q.hom) : x ≫ Q.inv = P.inv ≫ y := by
  rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]

variable {S : SieveCover P M ι} (L : LocalCocones F E S)

/-- The glued functor on the points of the members. -/
abbrev glued (D : {D : C // P D}) : CoverPoints (S.mem D) ⥤ (F.obj D ⥤ E) :=
  (L.sys D).functor (S.cover D)

/-- The comparison at a factorisation through a point of a member. -/
abbrev cellAt {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (p : CoverPoints (S.mem D')) :
    (L.glued D).obj ((S.pull (hC := hC) a).obj p) ≅
      (F.map D D').obj ⟨a⟩ ⋙ (L.glued D').obj p :=
  L.cell a p.idx p.pt p.mem (a ≫ p.pt) (S.comp_mem a p.mem) rfl

/-- The comparisons are natural in the points of the members. -/
theorem cellAt_natural {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    {p q : CoverPoints (S.mem D')} (f : p ⟶ q) :
    (L.glued D).map ((S.pull (hC := hC) a).map f) ≫ (L.cellAt a q).hom =
      (L.cellAt a p).hom ≫
        Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) ((L.glued D').map f) := by
  refine (S.cover D').naturality_of_local (S.pull (hC := hC) a ⋙ L.glued D)
    (L.glued D' ⋙ (Functor.whiskeringLeft _ _ E).obj ((F.map D D').obj ⟨a⟩))
    (fun p => (L.cellAt a p).hom) (fun i x y γ hx hy hγ => ?_) (fun i j x hi hj => ?_) f
  · simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map, SieveCover.pull_map_pathHom]
    erw [(L.sys D').functor_map_of_mem (S.cover D') i γ hx hy hγ]
    erw [(L.sys D).functor_map_of_mem (S.cover D) i (pathPrecomp hC a γ rfl rfl)
      (S.comp_mem a hx) (S.comp_mem a hy) fun t => S.comp_mem a (hγ t)]
    exact L.cell_move a i γ hx hy hγ _ _ rfl rfl _
  · simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map, SieveCover.pull_map_pathHom]
    erw [show pathPrecomp hC a (Path.refl x) rfl rfl = Path.refl (a ≫ x) from
      Path.ext (funext fun _ => rfl)]
    erw [(L.sys D).functor_map_switch (S.cover D) i j (a ≫ x) (S.comp_mem a hi)
      (S.comp_mem a hj), (L.sys D').functor_map_switch (S.cover D') i j x hi hj]
    exact L.cell_compare a i j x hi hj _ _ _ rfl

/-- The leg at a map: that of the deformed map. -/
def leg (D : {D : C // P D}) (f : D.1 ⟶ M) : F.obj D ⥤ E :=
  (L.glued D).obj ((S.cover D).pick f)

/-- The comparison of the glued cocone at a factorisation. -/
def legCell {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
    (w : a ≫ f' = f) : L.leg D f ≅ (F.map D D').obj ⟨a⟩ ⋙ L.leg D' f' :=
  (L.glued D).mapIso (asIso (S.cellHom (hC := hC) a f' w)) ≪≫
    L.cellAt a ((S.cover D').pick f')

/-- The comparison at a factorisation, through any path to the composite. -/
theorem legCell_eq {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
    (w : a ≫ f' = f) (y : D.1 ⟶ M) (hy : a ≫ ((S.cover D').pick f').pt = y)
    (hm : y ∈ S.mem D ((S.cover D').pick f').idx) (γ : Path ((S.cover D).pick f).pt y)
    (hγ : Path.Homotopic γ (((S.cover D).pickPath f).symm.trans
      (pathPrecomp hC a ((S.cover D').pickPath f') w hy))) :
    (L.legCell a f' f w).hom =
      (L.glued D).map (CoverPoints.pathHom (q := ⟨((S.cover D').pick f').idx, y, hm⟩) γ) ≫
        (L.cell a _ _ ((S.cover D').pick f').mem y hm hy).hom := by
  subst hy
  change (L.glued D).map (S.cellHom (hC := hC) a f' w) ≫ _ = _
  refine congrArg (fun η => η ≫ _) (congrArg (L.glued D).map ?_)
  exact InducedCategory.hom_ext (Path.Homotopic.Quotient.eq.2 hγ).symm

theorem legCell_comp {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1)
    (c : D.1 ⟶ D''.1) (f'' : D''.1 ⟶ M) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (hc : a ≫ b = c)
    (h' : b ≫ f'' = f') (h : a ≫ f' = f) (h'' : c ≫ f'' = f) (x : F.obj D) :
    (L.legCell a f' f h).hom.app x ≫
        (L.legCell b f'' f' h').hom.app (((F.map D D').obj ⟨a⟩).obj x) =
      (L.legCell c f'' f h'').hom.app x ≫
        (L.leg D'' f'').map ((F.mapComp a b c hc).hom.app x) := by
  let r := (S.cover D'').pick f''
  let β := S.cellHom (hC := hC) b f'' h'
  have nat := congrArg (fun η => NatTrans.app η x) (L.cellAt_natural a β)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at nat
  have e₁ : S.cellHom (hC := hC) a f' h ≫ (S.pull (hC := hC) a).map β =
      CoverPoints.pathHom (q := ⟨r.idx, a ≫ b ≫ r.pt, S.comp_mem a (S.comp_mem b r.mem)⟩)
        (((S.cover D).pickPath f).symm.trans
          (pathPrecomp hC a (pathPrecomp hC b ((S.cover D'').pickPath f'') h' rfl) h rfl)) := by
    subst h h'
    refine InducedCategory.hom_ext ?_
    let pre : C(D'.1 ⟶ M, D.1 ⟶ M) :=
      ⟨fun e => a ≫ e, (hC _ _ _).comp (continuous_const.prodMk continuous_id)⟩
    exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg
      (Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk ((S.cover D).pickPath (a ≫ b ≫ f''))).symm)
      (trans_map_conj pre (Path.Homotopic.Quotient.mk ((S.cover D').pickPath (b ≫ f'')))
        (Path.Homotopic.Quotient.mk (pathPrecomp hC b ((S.cover D'').pickPath f'') rfl rfl))))
  have hy : c ≫ r.pt = a ≫ b ≫ r.pt := by rw [← hc, Category.assoc]
  have e₂ := L.legCell_eq c f'' f h'' _ hy (S.comp_mem a (S.comp_mem b r.mem))
    (((S.cover D).pickPath f).symm.trans
      (pathPrecomp hC a (pathPrecomp hC b ((S.cover D'').pickPath f'') h' rfl) h rfl))
    (by
      refine (Path.Homotopic.refl _).hcomp ?_
      rw [show pathPrecomp hC a (pathPrecomp hC b ((S.cover D'').pickPath f'') h' rfl) h rfl =
        pathPrecomp hC c ((S.cover D'').pickPath f'') h'' hy from Path.ext (funext fun t => by
          simp [pathPrecomp_apply, ← hc])])
  have alg : ∀ {u₀ u₁ u₂ u₃ u₄ u₅ : E} (a₀ : u₀ ⟶ u₁) (ca : u₁ ⟶ u₂) (mb : u₂ ⟶ u₃)
      (cb : u₃ ⟶ u₄) (pb : u₁ ⟶ u₅) (cab : u₅ ⟶ u₃) {u₆ : E} (cc : u₅ ⟶ u₆) (m : u₆ ⟶ u₄),
      pb ≫ cab = ca ≫ mb → cab ≫ cb = cc ≫ m →
        (a₀ ≫ ca) ≫ mb ≫ cb = ((a₀ ≫ pb) ≫ cc) ≫ m := by
    intro u₀ u₁ u₂ u₃ u₄ u₅ a₀ ca mb cb pb cab u₆ cc m h₁ h₂
    simp only [Category.assoc]
    rw [← reassoc_of% h₁, h₂]
  have e₃ := congrArg (fun η => NatTrans.app η x)
    ((congrArg (L.glued D).map e₁).symm.trans ((L.glued D).map_comp _ _))
  refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (fun η => NatTrans.app η x) e₂).symm)
  refine Eq.trans ?_ (congrArg (fun u => (u ≫ _) ≫ _) e₃.symm)
  exact alg _ _ _ _ _ _ _ _ nat (L.cell_comp a b c r.idx r.pt r.mem (b ≫ r.pt) _ (a ≫ b ≫ r.pt)
    (S.comp_mem a (S.comp_mem b r.mem)) hc rfl rfl hy x)

/-- The glued cocone on the strict factorisations. -/
def cocone : F.SliceCocone M E where
  leg := L.leg
  cell := L.legCell
  cell_comp := L.legCell_comp

/-- The glued cocone with the action of all paths. -/
def pathCocone : F.PathCocone M E where
  cocone := L.cocone
  action :=
    { move := fun D {_ _} γ => (L.glued D).map ((S.cover D).pickHom γ)
      move_congr := fun D {_ _ _ _} h => by rw [(S.cover D).pickHom_congr h]
      move_refl := fun D f => by
        rw [(S.cover D).pickHom_refl]
        exact (L.glued D).map_id _
      move_trans := fun D {_ _ _} γ γ' => by
        rw [(S.cover D).pickHom_trans]
        exact (L.glued D).map_comp _ _
      move_postcomp := fun {X D a a'} α f {h h'} w w' => by
        let q := (S.cover D).pick f
        have hα : ∀ t, pathPostcomp hC α q.pt rfl rfl t ∈ S.mem X q.idx :=
          fun t => S.comp_mem (α t) q.mem
        have e := congrArg (L.glued X).map (S.pickHom_postcomp_comp_cellHom (hC := hC) α f w w')
        simp only [Functor.map_comp] at e
        erw [(L.sys X).functor_map_of_mem (S.cover X) q.idx (pathPostcomp hC α q.pt rfl rfl)
          (S.comp_mem a q.mem) (S.comp_mem a' q.mem) hα] at e
        unfold SliceCocone.act
        refine (Iso.eq_comp_inv _).2 ?_ |>.trans (Category.assoc _ _ _)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (fun η => η ≫ _) e).trans
          ((Category.assoc _ _ _).trans ((congrArg (fun η => _ ≫ η)
            (L.cell_act α q.idx q.pt q.mem _ _ rfl rfl hα)).trans (Category.assoc _ _ _).symm)))
      move_precomp := fun {X D} a {f f'} γ {h h'} w w' => by
        have e := congrArg (L.glued X).map (S.pickHom_comp_cellHom (hC := hC) a γ w w')
        simp only [Functor.map_comp] at e
        unfold SliceCocone.push
        refine (Iso.eq_comp_inv _).2 ?_ |>.trans (Category.assoc _ _ _)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (fun η => η ≫ _) e).trans
          ((Category.assoc _ _ _).trans ((congrArg (fun η => _ ≫ η)
            (L.cellAt_natural a _)).trans (Category.assoc _ _ _).symm))) }

/-- At a map of a member the glued cocone has the leg of that member. -/
def legIso (D : {D : C // P D}) (i : ι) (f : D.1 ⟶ M) (h : f ∈ S.mem D i) :
    L.pathCocone.cocone.leg D f ≅ ((L.sys D).sys i).obj ⟨⟨f, h⟩⟩ :=
  ((L.glued D).mapIso ((S.cover D).pickIso ⟨i, f, h⟩)).symm

/-- The comparisons of the glued cocone are those of the members. -/
theorem cell_legIso {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (i : ι) (f' : D'.1 ⟶ M)
    (h' : f' ∈ S.mem D' i) (f : D.1 ⟶ M) (h : f ∈ S.mem D i) (w : a ≫ f' = f) :
    (L.pathCocone.cocone.cell a f' f w).hom ≫
        Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) (L.legIso D' i f' h').hom =
      (L.legIso D i f h).hom ≫ (L.cell a i f' h' f h w).hom := by
  subst w
  have e₀ : CoverPoints.pathHom (p := ⟨i, a ≫ f', h⟩) ((S.cover D).pickPath (a ≫ f')) ≫
      S.cellHom (hC := hC) a f' rfl =
        (S.pull (hC := hC) a).map ((S.cover D').pickIso ⟨i, f', h'⟩).hom := by
    refine InducedCategory.hom_ext ?_
    refine (Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk ((S.cover D).pickPath (a ≫ f')))
      (Path.Homotopic.Quotient.mk ((S.cover D).pickPath (a ≫ f'))).symm
      (Path.Homotopic.Quotient.mk
        (pathPrecomp hC a ((S.cover D').pickPath f') rfl rfl))).symm.trans ?_
    rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    rfl
  have e₁ := ((L.glued D).map_comp _ _).symm.trans (congrArg (L.glued D).map e₀)
  have e₂ : (L.glued D).map ((S.cover D).pickIso ⟨i, a ≫ f', h⟩).hom ≫
      (L.pathCocone.cocone.cell a f' (a ≫ f') rfl).hom =
        (L.cell a i f' h' (a ≫ f') h rfl).hom ≫ Functor.whiskerLeft ((F.map D D').obj ⟨a⟩)
          ((L.glued D').map ((S.cover D').pickIso ⟨i, f', h'⟩).hom) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun η => η ≫ _) e₁).trans
      (L.cellAt_natural a _))
  exact inv_square ((L.glued D).mapIso ((S.cover D).pickIso ⟨i, a ≫ f', h⟩))
    (Functor.isoWhiskerLeft _ ((L.glued D').mapIso ((S.cover D').pickIso ⟨i, f', h'⟩))) e₂

/-- On common maps the identifications differ by the comparisons of the members. -/
theorem legIso_compare (D : {D : C // P D}) (i j : ι) (f : D.1 ⟶ M) (hi : f ∈ S.mem D i)
    (hj : f ∈ S.mem D j) :
    (L.legIso D i f hi).hom ≫ (L.sys D).compare i j f hi hj = (L.legIso D j f hj).hom := by
  rw [← (L.sys D).functor_map_switch (S.cover D) i j f hi hj]
  refine (Eq.trans (Category.id_comp _).symm (inv_square
    ((L.glued D).mapIso ((S.cover D).pickIso ⟨i, f, hi⟩))
    ((L.glued D).mapIso ((S.cover D).pickIso ⟨j, f, hj⟩)) (x := 𝟙 _) ?_)).symm
  refine (Category.comp_id _).trans ?_
  refine Eq.trans ?_ ((L.glued D).map_comp
    (CoverPoints.pathHom (p := ⟨i, f, hi⟩) (q := ⟨j, f, hj⟩) (Path.refl f))
    ((S.cover D).pickIso ⟨j, f, hj⟩).hom)
  rw [Functor.mapIso_hom]
  refine congrArg (L.glued D).map (Eq.trans ?_ ((S.cover D).pathHom_comp_pickIso
    (p := ⟨i, f, hi⟩) (q := ⟨j, f, hj⟩) (Path.refl f)).symm)
  rw [(S.cover D).pickHom_refl]
  exact (Category.comp_id _).symm

end LocalCocones

namespace SliceCocone.PathAction

variable {G : F.SliceCocone M E} (A : G.PathAction)

/-- The action of paths as a functor on the fundamental groupoid of the maps. -/
def functor (D : {D : C // P D}) : FundamentalGroupoid (D.1 ⟶ M) ⥤ (F.obj D ⥤ E) where
  obj f := G.leg D f.as
  map {f g} γ := Quotient.liftOn γ (fun p : Path f.as g.as => A.move D p)
    fun _ _ h => A.move_congr D h
  map_id f := A.move_refl D f.as
  map_comp {f g h} γ δ := by
    induction γ using Quotient.inductionOn with | h p =>
    induction δ using Quotient.inductionOn with | h q =>
    exact A.move_trans D p q

/-- The action of a composed path commutes with the comparisons. -/
theorem move_precomp_comp_cell {X D : {D : C // P D}} (a : X.1 ⟶ D.1) {f f' : D.1 ⟶ M}
    (γ : Path f f') {h h' : X.1 ⟶ M} (w : a ≫ f = h) (w' : a ≫ f' = h') :
    A.move X (pathPrecomp hC a γ w w') ≫ (G.cell a f' h' w').hom =
      (G.cell a f h w).hom ≫ Functor.whiskerLeft ((F.map X D).obj ⟨a⟩) (A.move D γ) := by
  rw [A.move_precomp a γ w w', push]
  simp

end SliceCocone.PathAction

namespace SieveCover

variable (S : SieveCover P M ι) {G G' : F.PathCocone M E}

include S in
/-- Isomorphisms of the legs at the maps of the members which agree on common maps and commute
with comparisons and with the paths in the members are those of an isomorphism of cocones. -/
theorem exists_iso
    (θ : ∀ D i f, f ∈ S.mem D i → (G.cocone.leg D f ≅ G'.cocone.leg D f))
    (hθ : ∀ D i j f (hi : f ∈ S.mem D i) (hj : f ∈ S.mem D j), θ D i f hi = θ D j f hj)
    (hcell : ∀ {D D'} (a : D.1 ⟶ D'.1) (i : ι) (f' : D'.1 ⟶ M) (h' : f' ∈ S.mem D' i) (f)
      (h : f ∈ S.mem D i) (w : a ≫ f' = f),
        (θ D i f h).hom ≫ (G'.cocone.cell a f' f w).hom = (G.cocone.cell a f' f w).hom ≫
          Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) (θ D' i f' h').hom)
    (hmove : ∀ D i {f g : D.1 ⟶ M} (γ : Path f g) (hf : f ∈ S.mem D i) (hg : g ∈ S.mem D i),
      (∀ t, γ t ∈ S.mem D i) →
        G.action.move D γ ≫ (θ D i g hg).hom = (θ D i f hf).hom ≫ G'.action.move D γ) :
    ∃ e : G ≅ G', ∀ D i f (h : f ∈ S.mem D i), PathCocone.appIso e D f = θ D i f h := by
  let A D := G.action.functor D
  let A' D := G'.action.functor D
  let pp : ∀ D (f : D.1 ⟶ M), (⟨f⟩ : FundamentalGroupoid (D.1 ⟶ M)) ≅
      ⟨((S.cover D).pick f).pt⟩ := fun D f =>
    (Groupoid.isoEquivHom _ _).symm (Path.Homotopic.Quotient.mk ((S.cover D).pickPath f))
  let app : ∀ D f, G.cocone.leg D f ≅ G'.cocone.leg D f := fun D f =>
    (A D).mapIso (pp D f) ≪≫ θ D _ _ ((S.cover D).pick f).mem ≪≫ ((A' D).mapIso (pp D f)).symm
  have natural : ∀ D {p q : CoverPoints (S.mem D)} (φ : p ⟶ q),
      (A D).map φ.hom ≫ (θ D q.idx q.pt q.mem).hom =
        (θ D p.idx p.pt p.mem).hom ≫ (A' D).map φ.hom := fun D p q φ =>
    (S.cover D).naturality_of_local (inducedFunctor _ ⋙ A D) (inducedFunctor _ ⋙ A' D)
      (fun p => (θ D p.idx p.pt p.mem).hom) (fun i _ _ γ hx hy hγ => hmove D i γ hx hy hγ)
      (fun i j x hi hj => by
        change (A D).map (𝟙 _) ≫ _ = _ ≫ (A' D).map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp _).trans ((congrArg Iso.hom (hθ D j i x hj hi)).trans
          (Category.comp_id _).symm)) φ
  have good : ∀ D i f (h : f ∈ S.mem D i), app D f = θ D i f h := by
    intro D i f h
    refine Iso.ext ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_))
    exact natural D (p := ⟨i, f, h⟩) ((S.cover D).pickIso ⟨i, f, h⟩).hom
  have move : ∀ D {f g : D.1 ⟶ M} (γ : Path f g),
      G.action.move D γ ≫ (app D g).hom = (app D f).hom ≫ G'.action.move D γ := by
    intro D f g γ
    have h₀ := natural D ((S.cover D).pickHom γ)
    have h₁ : ∀ (K : FundamentalGroupoid (D.1 ⟶ M) ⥤ (F.obj D ⥤ E)),
        K.map ((S.cover D).pickHom γ).hom = (K.mapIso (pp D f)).inv ≫
          K.map (X := ⟨f⟩) (Y := ⟨g⟩) (Path.Homotopic.Quotient.mk γ) ≫
            (K.mapIso (pp D g)).hom := fun K => by
      rw [Functor.mapIso_inv, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg K.map rfl
    rw [h₁, h₁] at h₀
    have alg : ∀ {u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : F.obj D ⥤ E} (x : u₀ ≅ u₁) (y : u₂ ≅ u₃)
        (x' : v₀ ≅ v₁) (y' : v₂ ≅ v₃) (s : u₁ ⟶ v₁) (t : u₃ ⟶ v₃) (m : u₀ ⟶ u₂) (m' : v₀ ⟶ v₂),
        (x.inv ≫ m ≫ y.hom) ≫ t = s ≫ x'.inv ≫ m' ≫ y'.hom →
          m ≫ y.hom ≫ t ≫ y'.inv = (x.hom ≫ s ≫ x'.inv) ≫ m' := by
      intro u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ x y x' y' s t m m' h
      simp only [Category.assoc, Iso.inv_comp_eq] at h
      rw [reassoc_of% h]
      simp
    exact alg ((A D).mapIso (pp D f)) ((A D).mapIso (pp D g)) ((A' D).mapIso (pp D f))
      ((A' D).mapIso (pp D g)) _ _ _ _ h₀
  refine ⟨PathCocone.isoMk app (fun {D D'} a f' f w => ?_) move, fun D i f h =>
    Iso.ext (congrArg Iso.hom (good D i f h))⟩
  let γ := (S.cover D').pickPath f'
  let p := (S.cover D').pick f'
  have h₁ := G.action.move_precomp_comp_cell a γ w rfl
  have h₂ := G'.action.move_precomp_comp_cell a γ w rfl
  have h₃ := move D (pathPrecomp hC a γ w rfl)
  have h₄ := move D' γ
  rw [good D p.idx (a ≫ p.pt) (S.comp_mem a p.mem)] at h₃
  rw [good D' p.idx p.pt p.mem] at h₄
  have : IsIso (G'.action.move D' γ) :=
    inferInstanceAs (IsIso ((A' D').map (X := ⟨f'⟩) (Y := ⟨p.pt⟩)
      (Path.Homotopic.Quotient.mk γ)))
  rw [← cancel_mono (Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) (G'.action.move D' γ))]
  simp only [Category.assoc]
  rw [← h₂, ← reassoc_of% h₃, hcell a p.idx p.pt p.mem _ _ rfl, reassoc_of% h₁,
    ← Functor.whiskerLeft_comp, h₄, Functor.whiskerLeft_comp]

end SieveCover

end DiskFunctor

end FactorizationHomology.Bridge

end
