import Canon.HigherFusion.Ribbon.Proofs.SectionTurns
import Canon.Lemmas.HigherFusion.Ribbon.ContainingIntervals

/-!
# The paths of the turns along operators that change the gap

The paths of a system of turns are natural in every operator between cells with one gap that is
the identity on the indices of the first two directions.  The cell that interpolates between the
gap of the source and that of the target over an interval of parameters joins such an operator to
one that keeps the gap, and the property passes between vertices with one image.

## Main results

* `HigherFusion.GapTurning.pathsNatural`: naturality at every vertex.
-/

universe w v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

namespace GapTurning

variable {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
  {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (φ : PseudoSection P (indexed M))
  {e e' e'' : BoxCell}

/-- The paths are natural in an operator at a vertex. -/
def PathsNatural (u : e' ⟶ e) (he : HasOneGap e) (he' : HasOneGap e')
    (k : Fin (e'.cell.dim + 1)) : Prop :=
  ∀ x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k)))),
    Conjugate (((indexed M).map u.op).toFunctor.map (T.path φ he (u.1.1 k) x).hom ≫
        (φ.liftTo u (OrderHom.const (Fin 1) k) (T.shift.app _ x)).hom)
      ((φ.liftTo u (OrderHom.const (Fin 1) k) x).hom ≫
        (T.path φ he' k (P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k))
          (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x)).hom)

/-- The paths at equal elements are conjugate. -/
theorem path_congr (he : HasOneGap e) {i i' : Fin (e.cell.dim + 1)}
    {x : P.obj (op (e.param (OrderHom.const (Fin 1) i)))}
    {x' : P.obj (op (e.param (OrderHom.const (Fin 1) i')))} (hi : i = i') (h : x ≍ x') :
    Conjugate (T.path φ he i x).hom (T.path φ he i' x').hom := by
  subst hi
  cases h
  exact Conjugate.refl _

/-- They are natural where the operator keeps the gap. -/
theorem pathsNatural_of_keepsGap (u : e' ⟶ e) (he : HasOneGap e) (he' : HasOneGap e')
    (k : Fin (e'.cell.dim + 1))
    (hu : KeepsGap (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
      OrderHom.id rfl)) : T.PathsNatural φ u he he' k := fun x =>
  (Conjugate.of_eq ((T.map_path φ u he he' k hu x).trans (Category.assoc _ _ _).symm)).trans
    (Conjugate.comp_eqToHom _ _)

/-- Two morphisms between equalities. -/
theorem conjugate_sandwich_comp {C : Type*} [Category C] {x x' y z z' : C} (p : x = x')
    (f : x' ⟶ y) (g : y ⟶ z) (q : z = z') :
    Conjugate (eqToHom p ≫ f ≫ g ≫ eqToHom q) (f ≫ g) := by
  subst p q
  simp [Conjugate.refl]

/-- The lifts along a composite are the composites of the lifts. -/
theorem liftTo_comp (v : e'' ⟶ e') (u : e' ⟶ e) (k : Fin (e''.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))))) :
    Conjugate (φ.liftTo (v ≫ u) (OrderHom.const (Fin 1) k) x).hom
      (((indexed M).map v.op).toFunctor.map
          (φ.liftTo u (OrderHom.const (Fin 1) (v.1.1 k)) x).hom ≫
        (φ.liftTo v (OrderHom.const (Fin 1) k) (P.map (restrictMap u
          (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k))) (OrderHom.const (Fin 1) (v.1.1 k))
            OrderHom.id rfl).op x)).hom) :=
  (Conjugate.of_eq (φ.iso_comp (restrictMap u (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))
      (OrderHom.const (Fin 1) (v.1.1 k)) OrderHom.id rfl).op
    (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k)) (OrderHom.const (Fin 1) k)
      OrderHom.id rfl).op x)).trans (conjugate_sandwich_comp _ _ _ _)

/-- A composite acts as the composite. -/
theorem map_map_conjugate (v : e'' ⟶ e') (u : e' ⟶ e) {a b : (indexed M).obj (op e)}
    (f : a ⟶ b) :
    Conjugate (((indexed M).map (v ≫ u).op).toFunctor.map f)
      (((indexed M).map v.op).toFunctor.map (((indexed M).map u.op).toFunctor.map f)) :=
  ⟨_, _, Functor.congr_hom (congrArg Cat.Hom.toFunctor ((indexed M).map_comp u.op v.op)) f⟩

/-- The lift of the shifted restriction along a composite. -/
theorem liftTo_shift (v : e'' ⟶ e') (u : e' ⟶ e) (k : Fin (e''.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))))) :
    Conjugate (φ.liftTo v (OrderHom.const (Fin 1) k) (P.map (restrictMap u
          (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k))) (OrderHom.const (Fin 1) (v.1.1 k))
            OrderHom.id rfl).op (T.shift.app _ x))).hom
      (φ.liftTo v (OrderHom.const (Fin 1) k) (T.shift.app _ (P.map (restrictMap u
          (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k))) (OrderHom.const (Fin 1) (v.1.1 k))
            OrderHom.id rfl).op x))).hom :=
  liftTo_conjugate φ v (OrderHom.const (Fin 1) k) (NatTrans.naturality_apply T.shift _ x).symm

/-- The restriction along a composite. -/
theorem map_restrictMap_map (v : e'' ⟶ e') (u : e' ⟶ e) (k : Fin (e''.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))))) :
    P.map (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k)) (OrderHom.const (Fin 1) k)
        OrderHom.id rfl).op (P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))
          (OrderHom.const (Fin 1) (v.1.1 k)) OrderHom.id rfl).op x) =
      P.map (restrictMap (v ≫ u) (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))
        (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x :=
  (P.map_comp_apply _ _ x).symm

/-- Naturality in two operators gives naturality in the composite. -/
theorem PathsNatural.comp {v : e'' ⟶ e'} {u : e' ⟶ e} {he : HasOneGap e} {he' : HasOneGap e'}
    {he'' : HasOneGap e''} {k : Fin (e''.cell.dim + 1)}
    (hv : T.PathsNatural φ v he' he'' k) (hu : T.PathsNatural φ u he he' (v.1.1 k)) :
    T.PathsNatural φ (v ≫ u) he he'' k := by
  intro x
  let F := ((indexed M).map v.op).toFunctor
  have h := ((Conjugate.of_eq (F.map_comp _ _).symm).trans (Conjugate.map F (hu x))).trans
    (Conjugate.of_eq (F.map_comp _ _))
  have h' := hv (P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))
    (OrderHom.const (Fin 1) (v.1.1 k)) OrderHom.id rfl).op x)
  exact (((map_map_conjugate v u _).comp (liftTo_comp φ v u k (T.shift.app _ x))).trans
      ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans
        ((h.comp (liftTo_shift T φ v u k x)).trans
          ((Conjugate.of_eq (Category.assoc _ _ _)).trans
            (((Conjugate.refl _).comp h').trans
              (Conjugate.of_eq (Category.assoc _ _ _).symm)))))).trans
    ((liftTo_comp φ v u k x).symm.comp
      (T.path_congr φ he'' rfl (heq_of_eq (map_restrictMap_map v u k x))))

/-- Conjugates after conjugate isomorphisms through an identity functor are conjugate. -/
theorem conjugate_cancel {C : Cat.{v, u}} {F : C ⟶ C} (hF : F = 𝟙 C) {a b a' b' : C} {X : a ⟶ b}
    {Y : a' ⟶ b'} (hb : b = b') {w w' : C} {L : F.toFunctor.obj b ≅ w}
    {L' : F.toFunctor.obj b' ≅ w'} (hL : Conjugate L.hom L'.hom)
    (h : Conjugate (F.toFunctor.map X ≫ L.hom) (F.toFunctor.map Y ≫ L'.hom)) : Conjugate X Y := by
  subst hF hb
  obtain ⟨p, q, hL⟩ := hL
  subst q
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hL
  rw [hL] at h
  obtain ⟨p', q', h⟩ := h
  obtain rfl : a = a' := p'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [cancel_mono] at h
  exact Conjugate.of_eq h

/-- The inclusion of a cell over a point keeps the gap. -/
theorem keepsGap_restrictMap_restrictOperator (he : HasOneGap e) (k : Fin (e.cell.dim + 1)) :
    KeepsGap (restrictMap (restrictOperator e.cell (OrderHom.const (Fin 1) k))
      (OrderHom.const (Fin 1) k) (OrderHom.const (Fin 1) (0 : Fin 1)) OrderHom.id rfl) where
  len_source := he
  len_target := he
  left_eq i _ s := congrArg ((e.cell.I i).b 0) ((map_const_map k s).trans
    (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s).symm))
  right_eq i _ s := congrArg ((e.cell.I i).a _) ((map_const_map k s).trans
    (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s).symm))

/-- Naturality over a point of the source gives it at the point. -/
theorem pathsNatural_of_restrict (u : e' ⟶ e) (he : HasOneGap e) (he' : HasOneGap e')
    (k : Fin (e'.cell.dim + 1))
    (h : T.PathsNatural φ (restrictOperator e'.cell (OrderHom.const (Fin 1) k) ≫ u) he
      he' (0 : Fin 1)) :
    T.PathsNatural φ u he he' k := by
  intro x
  let v : e'.param (OrderHom.const (Fin 1) k) ⟶ e' :=
    restrictOperator e'.cell (OrderHom.const (Fin 1) k)
  let F := ((indexed M).map v.op).toFunctor
  have hv : T.PathsNatural φ v he' he' (0 : Fin 1) :=
    T.pathsNatural_of_keepsGap φ v he' he' (0 : Fin 1)
      (keepsGap_restrictMap_restrictOperator he' k)
  have h' := hv (P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k))
    (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x)
  have hp := T.path_congr φ (e := e'.param (OrderHom.const (Fin 1) k)) he' rfl
    (heq_of_eq (map_restrictMap_map v u (0 : Fin 1) x))
  refine conjugate_cancel (M.map_id _)
    (congrArg (φ.paramVal (OrderHom.const (Fin 1) k)) (NatTrans.naturality_apply T.shift _ x).symm)
    (L := φ.liftTo v (OrderHom.const (Fin 1) (0 : Fin 1)) _)
    (L' := φ.liftTo v (OrderHom.const (Fin 1) (0 : Fin 1)) _)
    (liftTo_shift T φ v u (0 : Fin 1) x) ?_
  exact (((Conjugate.of_eq (F.map_comp _ _)).comp (Conjugate.refl _)).trans
      ((Conjugate.of_eq (Category.assoc _ _ _)).trans
        (((map_map_conjugate v u _).symm.comp (liftTo_comp φ v u (0 : Fin 1) _).symm).trans
          ((h x).trans ((liftTo_comp φ v u (0 : Fin 1) x).comp hp.symm))))).trans
    ((Conjugate.of_eq (Category.assoc _ _ _)).trans
      (((Conjugate.refl _).comp h'.symm).trans
        ((Conjugate.of_eq (Category.assoc _ _ _).symm).trans
          ((Conjugate.of_eq (F.map_comp _ _).symm).comp (Conjugate.refl _)))))

/-- Composites of conjugates through equalities are conjugate. -/
theorem conjugate_comp_congr {C : Type*} [Category C] {x y z w x' y' z' w' : C} {f : x ⟶ y}
    {g : z ⟶ w} {f' : x' ⟶ y'} {g' : z' ⟶ w'} (hf : Conjugate f f') (hg : Conjugate g g')
    (q : y = z) (q' : y' = z') : Conjugate (f ≫ eqToHom q ≫ g) (f' ≫ eqToHom q' ≫ g') := by
  subst q q'
  simpa using hf.comp hg

/-- A square of paths carried along edges, with ends named up to equalities. -/
theorem conjugate_transfer {C : Type*} [Category C]
    {xi yi zi wi xj yj zj wj ai bi : C} {Pi : xi ⟶ yi} {SLi : yi ⟶ zi} {Li : xi ⟶ ai} {Qi : ai ⟶ wi}
    {Pj : xj ⟶ yj} {SLj : yj ⟶ zj} {Lj : xj ⟶ bi} {Qj : bi ⟶ wj}
    {e₀ e₁ d₀ d₁ f₀ f₁ : C} {E : e₀ ⟶ e₁} {Q₀ : e₀ ⟶ d₀} {Q₁ : e₁ ⟶ d₁} {SE : f₀ ⟶ f₁}
    (h : Conjugate (Pi ≫ SLi) (Li ≫ Qi)) (hP : Conjugate Pj Pi)
    (p : ai = e₀) (hL : Conjugate Lj (Li ≫ eqToHom p ≫ E))
    (q : zi = f₀) (hS : Conjugate SLj (SLi ≫ eqToHom q ≫ SE))
    (hQ₀ : Conjugate Qi Q₀) (hQ₁ : Conjugate Qj Q₁) (r : d₀ = f₀) (r' : f₁ = d₁)
    (hE : E ≫ Q₁ = Q₀ ≫ eqToHom r ≫ SE ≫ eqToHom r') :
    Conjugate (Pj ≫ SLj) (Lj ≫ Qj) := by
  subst p q r r'
  obtain ⟨h₀, h₁, rfl⟩ := hP
  obtain ⟨a₀, a₁, rfl⟩ := hQ₁
  cases h₀
  cases h₁
  cases a₁
  obtain ⟨b₀, b₁, rfl⟩ := hL
  obtain ⟨c₀, c₁, rfl⟩ := hS
  obtain ⟨g₀, g₁, rfl⟩ := hQ₀
  obtain ⟨i₀, i₁, h⟩ := h
  subst c₁ b₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc] at h hE ⊢
  rw [reassoc_of% h, hE]
  simp [Conjugate.refl]

/-- Naturality passes between vertices with the same image. -/
theorem PathsNatural.transfer {u : e' ⟶ e} {he : HasOneGap e} {he' : HasOneGap e'} {m : ℕ}
    (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1)) (i j : Fin (m + 1))
    (hα : u.1.1.comp α' = OrderHom.const _ (u.1.1 (α' j)))
    (h : T.PathsNatural φ u he he' (α' i)) : T.PathsNatural φ u he he' (α' j) := by
  intro x
  let g : P.obj (op (e.param (u.1.1.comp α'))) :=
    P.map (paramOp (OrderHom.const (Fin 1) (u.1.1 (α' j))) (u.1.1.comp α')
      (OrderHom.const (Fin (m + 1)) (0 : Fin 1)) hα.symm).op x
  let a : ParamElement e P := ⟨m, u.1.1.comp α', g⟩
  let b : ParamElement e' P := ParamElement.pull u α' g
  let f : point (u.1.1 (α' j)) x ⟶ a := ⟨OrderHom.const _ (0 : Fin 1), hα.symm, rfl⟩
  have hv : ∀ l : Fin (m + 1), a.vertex l = point (u.1.1 (α' j)) x := fun l =>
    (ParamElement.vertex_map f l).trans (ParamElement.vertex_self x)
  have hij : u.1.1 (α' i) = u.1.1 (α' j) := DFunLike.congr_fun hα i
  have hx : (a.vertex j).element = x :=
    eq_of_heq (congr_arg_heq ParamElement.element (hv j))
  have hx' : (a.vertex i).element ≍ (a.vertex j).element :=
    congr_arg_heq ParamElement.element ((hv i).trans (hv j).symm)
  have hs : ∀ l : Fin (m + 1), T.shift.app _ (a.vertex l).element =
      ((a.mapAlong T.shift).vertex l).element := fun l =>
    NatTrans.naturality_apply T.shift _ g
  have hSg : ParamElement.pull u α' (T.shift.app _ g) = b.mapAlong T.shift :=
    congrArg (fun q => (⟨m, α', q⟩ : ParamElement e' P))
      (NatTrans.naturality_apply T.shift _ g).symm
  have hid : ∀ {c : ParamElement e P} {c₀ : ParamElement e P} (f : c₀ ⟶ c) (p q : Fin (c.dim + 1)),
      f.reparam p = f.reparam q → Conjugate (φ.edge c p q).hom
        (𝟙 (φ.read.obj (c₀.vertex (f.reparam p)))) := fun f p q hpq => by
    refine (φ.edge_conjugate_of_hom f p q).trans ?_
    rw [← hpq]
    exact Conjugate.of_eq (φ.edge_self _ _)
  have hlift : ∀ (g : P.obj (op (e.param (u.1.1.comp α')))) {z : (indexed M).obj (op e)},
      Conjugate (φ.edge ⟨m, u.1.1.comp α', g⟩ i j).hom (𝟙 z) →
      Conjugate (φ.liftTo u (OrderHom.const (Fin 1) (α' j))
          ((⟨m, u.1.1.comp α', g⟩ : ParamElement e P).vertex j).element).hom
        ((φ.liftTo u (OrderHom.const (Fin 1) (α' i))
          ((⟨m, u.1.1.comp α', g⟩ : ParamElement e P).vertex i).element).hom ≫
          eqToHom (congrArg φ.read.obj (ParamElement.pull_vertex u α' g i)) ≫
            (φ.edge (ParamElement.pull u α' g) i j).hom) := fun g {z} hg =>
    (Conjugate.id_comp _ ((Conjugate.map _ hg).trans
      (Conjugate.of_eq (((indexed M).map u.op).toFunctor.map_id z)))).symm.trans
        ((Conjugate.of_eq (φ.map_edge u α' g i j)).trans
          ((Conjugate.of_eq ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
              (Category.assoc _ _ _).symm)).trans
            (Conjugate.comp_eqToHom _ (congrArg φ.read.obj
              (ParamElement.pull_vertex u α' g j)).symm)))
  have hg := hid f i j rfl
  have hSg' := hid (ParamElement.mapAlongHom T.shift f) i j rfl
  have hq : φ.paramVal (OrderHom.const (Fin 1) (α' i))
        (P.map (restrictMap u (u.1.1.comp (OrderHom.const (Fin 1) (α' i)))
          (OrderHom.const (Fin 1) (α' i)) OrderHom.id rfl).op
          (T.shift.app _ (a.vertex i).element)) =
      φ.read.obj ((b.mapAlong T.shift).vertex i) :=
    congrArg φ.read.obj ((congrArg (fun y => ParamElement.pull u (OrderHom.const (Fin 1) (α' i)) y)
      (hs i)).trans ((ParamElement.pull_vertex u α' (T.shift.app _ g) i).trans
        (congrArg (fun q => (⟨m, α', q⟩ : ParamElement e' P).vertex i)
          (NatTrans.naturality_apply T.shift _ g).symm)))
  have hS : Conjugate
      (φ.liftTo u (OrderHom.const (Fin 1) (α' j)) (T.shift.app _ (a.vertex j).element)).hom
      ((φ.liftTo u (OrderHom.const (Fin 1) (α' i)) (T.shift.app _ (a.vertex i).element)).hom ≫
        eqToHom hq ≫ (φ.edge (b.mapAlong T.shift) i j).hom) :=
    (liftTo_conjugate φ u (OrderHom.const (Fin 1) (α' j)) (hs j)).trans
      ((hlift (T.shift.app _ g) hSg').trans (conjugate_comp_congr
        (liftTo_conjugate φ u (OrderHom.const (Fin 1) (α' i)) (hs i)).symm
        (φ.edge_conjugate_congr hSg rfl rfl) _ hq))
  have key : Conjugate
      (((indexed M).map u.op).toFunctor.map
          (T.path φ he (u.1.1 (α' j)) (a.vertex j).element).hom ≫
        (φ.liftTo u (OrderHom.const (Fin 1) (α' j)) (T.shift.app _ (a.vertex j).element)).hom)
      ((φ.liftTo u (OrderHom.const (Fin 1) (α' j)) (a.vertex j).element).hom ≫
        (T.path φ he' (α' j) (P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 (α' j)))
          (OrderHom.const (Fin 1) (α' j)) OrderHom.id rfl).op (a.vertex j).element)).hom) :=
    conjugate_transfer (h (a.vertex i).element)
      (Conjugate.map _ (T.path_congr φ he hij.symm hx'.symm))
      (congrArg φ.read.obj (ParamElement.pull_vertex u α' g i))
      (hlift g hg)
      hq hS
      (T.path_congr φ he' rfl (congr_arg_heq ParamElement.element
        (ParamElement.pull_vertex u α' g i)))
      (T.path_congr φ he' rfl (congr_arg_heq ParamElement.element
        (ParamElement.pull_vertex u α' g j)))
      (congrArg φ.read.obj (ParamElement.mapAlong_vertex T.shift b i).symm)
      (congrArg φ.read.obj (ParamElement.mapAlong_vertex T.shift b j))
      (T.edge_comp_path φ he' b i j)
  exact hx ▸ key

end GapTurning

variable {e e' : BoxCell} (u : e' ⟶ e) (k : Fin (e'.cell.dim + 1))

/-- The intervals of the source at a point, over an interval of parameters. -/
abbrev sourceIntervals (i : Fin 3) : IntSimplex (e'.cell.len i) 1 :=
  (e'.cell.I i).spatial (OrderHom.const (Fin 2) k)

/-- The intervals of the target that contain them. -/
abbrev targetIntervals (i : Fin 3) : IntSimplex (e'.cell.len i) 1 :=
  ((e.cell.I i).spatial (OrderHom.const (Fin 2) (u.1.1 k))).reindex (u.1.2 i)

/-- The intervals at the far end of the interpolation: those of the target in the first two
directions, those of the source in the last. -/
abbrev farIntervals (i : Fin 3) : IntSimplex (e'.cell.len i) 1 :=
  if i = 2 then sourceIntervals k i else targetIntervals u k i

/-- The intervals of the source lie in those of the target. -/
theorem intervalsWithin_targetIntervals (i : Fin 3) :
    IntervalsWithin (targetIntervals u k i) (sourceIntervals k i) := fun j s => by
  have h := u.2 i j (ExtSimplex.map (OrderHom.const (Fin 2) k) s)
  rw [← ExtSimplex.map_comp] at h
  exact h

/-- The weights of the interpolation. -/
abbrev interpolationWeight : Fin 2 → ℝ :=
  ![0, 1]

variable (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j)

/-- The interpolation between the gap of the source and that of the target. -/
def interpolationCell : BoxCell :=
  ⟨1, e'.cell.len, fun i => IntSimplex.conv interpolationWeight (sourceIntervals k i)
    (farIntervals u k i), fun i => by
      have hS : IsSeparatedFamily (sourceIntervals k i) :=
        IsSeparatedFamily.spatial (fun _ _ h s => e'.cell.separated i h s) _
      refine hS.conv ?_ _
      by_cases hi : i = 2
      · simpa [farIntervals, hi] using hS
      · simp only [farIntervals, hi, if_false]
        exact (IsSeparatedFamily.spatial (fun _ _ h s => e.cell.separated i h s) _).reindex _
          fun a b h => Fin.ext (by rw [← hidx i hi a, ← hidx i hi b, h])⟩

/-- It maps to the target. -/
def interpolationToTarget : interpolationCell u k hidx ⟶ e :=
  ⟨(OrderHom.const (Fin 2) (u.1.1 k), u.1.2), fun i j s =>
    (IntervalsWithin.conv (intervalsWithin_targetIntervals u k i)
      (by
        by_cases hi : i = 2
        · simpa [farIntervals, hi] using intervalsWithin_targetIntervals u k i
        · simpa [farIntervals, hi] using intervalsWithin_refl (targetIntervals u k i))
      interpolationWeight) j s⟩

/-- At the first end it has the intervals of the source. -/
theorem interpolationCell_zero (i : Fin 3) {m : ℕ} :
    ((interpolationCell u k hidx).cell.I i).spatial (OrderHom.const (Fin (m + 1)) (0 : Fin 2)) =
      (sourceIntervals k i).spatial (OrderHom.const (Fin (m + 1)) (0 : Fin 2)) :=
  (IntSimplex.conv_spatial _ _ _ _).trans (IntSimplex.conv_eq_left (fun _ => rfl) _ _)

/-- At the last end it has the far intervals. -/
theorem interpolationCell_one (i : Fin 3) {m : ℕ} :
    ((interpolationCell u k hidx).cell.I i).spatial (OrderHom.const (Fin (m + 1)) (1 : Fin 2)) =
      (farIntervals u k i).spatial (OrderHom.const (Fin (m + 1)) (1 : Fin 2)) :=
  (IntSimplex.conv_spatial _ _ _ _).trans (IntSimplex.conv_eq_right (fun _ => rfl) _ _)

/-- The point of the source maps to its first end. -/
def interpolationStart :
    e'.param (OrderHom.const (Fin 1) k) ⟶ interpolationCell u k hidx :=
  ⟨(OrderHom.const (Fin 1) (0 : Fin 2), fun _ => OrderHom.id), fun i j s => by
    have hk : ExtSimplex.map (OrderHom.const (Fin 2) k)
        (ExtSimplex.map (OrderHom.const (Fin 1) (0 : Fin 2)) s) =
          ExtSimplex.map (OrderHom.const (Fin 1) k) s := (ExtSimplex.map_comp _ _ s).symm
    exact ⟨((congrArg (fun I => I.a j s) (interpolationCell_zero u k hidx (m := 0) i)).trans
        (congrArg ((e'.cell.I i).a j) hk)).le,
      ((congrArg (fun I => I.b j s) (interpolationCell_zero u k hidx (m := 0) i)).trans
        (congrArg ((e'.cell.I i).b j) hk)).ge⟩⟩

/-- The start keeps the gap. -/
theorem keepsGap_interpolationStart (he' : HasOneGap e') :
    KeepsGap (restrictMap (interpolationStart u k hidx) (OrderHom.const (Fin 1) (0 : Fin 2))
      (OrderHom.const (Fin 1) (0 : Fin 1)) OrderHom.id rfl) where
  len_source := he'
  len_target := he'
  left_eq i _ s := by
    have h := congrArg (fun I => I.b 0 (ExtSimplex.map OrderHom.id s))
      (interpolationCell_zero u k hidx (m := 0) i)
    refine Eq.trans ?_ h.symm
    exact congrArg ((e'.cell.I i).b 0) ((map_const_map k s).trans
      ((ExtSimplex.map_comp (OrderHom.const (Fin 1) (0 : Fin 2)) (OrderHom.const (Fin 2) k)
        (ExtSimplex.map OrderHom.id s)).symm.trans
          (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s))).symm)
  right_eq i _ s := by
    have h := congrArg (fun I => I.a (Fin.last _) (ExtSimplex.map OrderHom.id s))
      (interpolationCell_zero u k hidx (m := 0) i)
    refine Eq.trans ?_ h.symm
    exact congrArg ((e'.cell.I i).a _) ((map_const_map k s).trans
      ((ExtSimplex.map_comp (OrderHom.const (Fin 1) (0 : Fin 2)) (OrderHom.const (Fin 2) k)
        (ExtSimplex.map OrderHom.id s)).symm.trans
          (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s))).symm)

/-- The far end keeps the gap. -/
theorem keepsGap_interpolationToTarget (he : HasOneGap e) (he' : HasOneGap e') :
    KeepsGap (restrictMap (interpolationToTarget u k hidx)
      (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) (1 : Fin 2)) OrderHom.id rfl) where
  len_source := he'
  len_target := he
  left_eq i hi s := by
    have h := congrArg (fun I => I.b 0 s) (interpolationCell_one u k hidx (m := 0) i)
    refine h.trans ?_
    simp only [farIntervals, hi, if_false]
    exact congrArg₂ ((e.cell.I i).b) (Fin.ext (hidx i hi 0)) ((ExtSimplex.map_comp _ _ s).symm.trans
      (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s)).symm)
  right_eq i hi s := by
    have h := congrArg (fun I => I.a (Fin.last _) s) (interpolationCell_one u k hidx (m := 0) i)
    refine h.trans ?_
    simp only [farIntervals, hi, if_false]
    exact congrArg₂ ((e.cell.I i).a)
      (Fin.ext ((hidx i hi _).trans ((he' i hi).trans (he i hi).symm)))
      ((ExtSimplex.map_comp _ _ s).symm.trans
        (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s)).symm)

namespace GapTurning

variable {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
  {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, w}} (φ : PseudoSection P (indexed M))

/-- **The paths are natural in operators that are the identity on the indices of the first two
directions.** -/
theorem pathsNatural (he : HasOneGap e) (he' : HasOneGap e')
    (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j) : T.PathsNatural φ u he he' k := by
  have hC : HasOneGap (interpolationCell u k hidx) := he'
  refine T.pathsNatural_of_restrict φ u he he' k ?_
  exact PathsNatural.comp T φ (v := interpolationStart u k hidx)
    (u := interpolationToTarget u k hidx) (he' := hC)
    (T.pathsNatural_of_keepsGap φ (interpolationStart u k hidx) hC he' (0 : Fin 1)
      (keepsGap_interpolationStart u k hidx he'))
    (PathsNatural.transfer T φ (u := interpolationToTarget u k hidx) (he' := hC)
      (OrderHom.id (α := Fin 2)) (1 : Fin 2) (0 : Fin 2) rfl
      (T.pathsNatural_of_keepsGap φ (interpolationToTarget u k hidx) he hC (1 : Fin 2)
        (keepsGap_interpolationToTarget u k hidx he he')))

end GapTurning

end HigherFusion

end
