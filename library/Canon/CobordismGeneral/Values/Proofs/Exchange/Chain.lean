import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.TerminalRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairAdjoints
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.CobordismGeneral.Values.Proofs.Exchange.Family

/-!
# Chains of objects in one direction

For a trisimplicial space and a finite sequence of its objects, the fibres over these objects of
the levels of the first direction are bisimplicial spaces, functorial in the sequence. When the
trisimplicial space is Segal in every direction they form a family of bisimplicial Segal spaces:
a sequence cut at an object gives pairs of the two parts, and a sequence of one object gives a
contractible value.

## Main definitions and results

* `CobordismGeneral.Exchange.ChainShape`: the category of sequences of objects.
* `CobordismGeneral.Exchange.chainFibre`: the fibres, with `isSegalFamily_chainFibre`.
* `CobordismGeneral.Exchange.IsTripleSegal`: the conditions on the trisimplicial space.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace CobordismGeneral.Exchange

variable (S : Type w)

/-- A nonempty finite sequence of objects. -/
structure ChainShape : Type w where
  /-- The number of steps. -/
  len : ℕ
  /-- The objects. -/
  mark : Fin (len + 1) → S

namespace ChainShape

variable {S}

/-- A map to a sequence: a monotone choice of its objects among those of the source. -/
structure Hom (c d : ChainShape S) : Type where
  /-- The choice. -/
  index : ⦋d.len⦌ ⟶ ⦋c.len⦌
  mark_eq : ∀ v : Fin (d.len + 1), c.mark (index.toOrderHom v) = d.mark v

/-- Maps of sequences compose in the opposite order of the choices. -/
instance : Category.{0} (ChainShape S) where
  Hom c d := Hom c d
  id c := ⟨𝟙 _, fun _ => rfl⟩
  comp f g := ⟨g.index ≫ f.index, fun v => (f.mark_eq _).trans (g.mark_eq v)⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by simp

/-- A map of sequences is its choice. -/
@[ext]
theorem hom_ext {c d : ChainShape S} {f g : c ⟶ d} (h : Hom.index f = Hom.index g) : f = g :=
  match f, g, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- The sequence of some objects of a sequence, with the map to it. -/
abbrev restrict (c : ChainShape S) {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋c.len⦌) : ChainShape S :=
  ⟨m, fun v => c.mark (θ.toOrderHom v)⟩

/-- The map to a restriction. -/
abbrev toRestrict (c : ChainShape S) {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋c.len⦌) : c ⟶ c.restrict θ :=
  ⟨θ, fun _ => rfl⟩

end ChainShape

/-- A trisimplicial space is Segal in its three directions. -/
structure IsTripleSegal (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w}))) :
    Prop where
  /-- The last direction is Segal. -/
  row : ∀ (k a : SimplexCategoryᵒᵖ), IsSegalSpace ((W.obj k).obj a)
  /-- The middle direction is Segal. -/
  column : ∀ (k b : SimplexCategoryᵒᵖ), IsSegalSpace (W.obj k ⋙ (evaluation _ _).obj b)
  /-- The first direction is Segal. -/
  depth : ∀ (a b : SimplexCategoryᵒᵖ),
    IsSegalSpace (W ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj b)

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w}))}

/-- The powers of the values over one object by the vertices of a simplex. -/
abbrev objectPower (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w})))
    (a : SimplexCategoryᵒᵖ) : SimplicialObject (SimplicialObject SSet.{w}) :=
  W _⦋0⦌ ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (vertexPower.obj a)

/-- The map of powers of a choice of vertices. -/
abbrev objectPowerMap (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w})))
    {a a' : SimplexCategoryᵒᵖ} (f : a ⟶ a') : objectPower W a ⟶ objectPower W a' :=
  Functor.whiskerLeft (W _⦋0⦌)
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).map (vertexPower.map f))

/-- The values at the vertices. -/
def objectLeg (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w})))
    (a : SimplexCategoryᵒᵖ) : W.obj a ⟶ objectPower W a where
  app p :=
    { app := fun q => vertexPower.lift a fun v =>
        ((W.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app p).app q
      naturality := fun _ _ ψ => vertexPower.hom_ext fun v =>
        ((W.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app p).naturality ψ }
  naturality _ _ φ := NatTrans.ext (funext fun q => vertexPower.hom_ext fun v =>
    congrArg (fun t => t.app q) ((W.map (SimplexCategory.const ⦋0⦌ a.unop v).op).naturality φ))

/-- The values at the vertices commute with the choices of vertices. -/
theorem objectLeg_naturality {a a' : SimplexCategoryᵒᵖ} (f : a ⟶ a') :
    objectLeg W a ≫ objectPowerMap W f = W.map f ≫ objectLeg W a' := by
  refine NatTrans.ext (funext fun p => NatTrans.ext (funext fun q =>
    vertexPower.hom_ext fun v => ?_))
  change ((W.map (SimplexCategory.const ⦋0⦌ a.unop (f.unop.toOrderHom v)).op).app p).app q =
    ((W.map f).app p).app q ≫ ((W.map (SimplexCategory.const ⦋0⦌ a'.unop v).op).app p).app q
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← W.map_comp, ← Quiver.Hom.op_unop f, ← op_comp,
    SimplexCategory.const_comp]
  rfl

/-- The objects of a trisimplicial space. -/
abbrev Objects (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w}))) : Type w :=
  levelPoint (W _⦋0⦌) 0

/-- A sequence of objects as a point of the power by its vertices. -/
def chainPoint (c : ChainShape (Objects W)) : levelPoint (objectPower W (op ⦋c.len⦌)) 0 :=
  fun v => c.mark v

/-- The point of a sequence goes to that of its restriction. -/
theorem mapPoint_chainPoint {c d : ChainShape (Objects W)} (f : c ⟶ d) :
    mapPoint (objectPowerMap W f.index.op) (chainPoint c) = chainPoint d :=
  funext fun v => f.mark_eq v

/-- The maps from the point along a map of sequences. -/
theorem pointRows_chainPoint {c d : ChainShape (Objects W)} (f : c ⟶ d) :
    pointRows (chainPoint c) ≫ objectPowerMap W f.index.op =
      𝟙 terminalRows ≫ pointRows (chainPoint d) := by
  refine terminalRows_hom_ext ?_
  have e : mapPoint (pointRows (chainPoint c) ≫ objectPowerMap W f.index.op) terminalPoint =
      mapPoint (objectPowerMap W f.index.op) (mapPoint (pointRows (chainPoint c)) terminalPoint) :=
    rfl
  rw [e, mapPoint_pointRows, mapPoint_chainPoint, Category.id_comp, mapPoint_pointRows]

/-- The fibres over the sequences of objects. -/
def chainFibre (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w}))) :
    ChainShape (Objects W) ⥤ SimplicialObject (SimplicialObject SSet.{w}) where
  obj c := hoPullbackRows (objectLeg W (op ⦋c.len⦌)) (pointRows (chainPoint c))
  map {c d} f := hoPullbackRows.map (W.map f.index.op) (𝟙 _) (objectPowerMap W f.index.op)
    (objectLeg_naturality f.index.op) (pointRows_chainPoint f)
  map_id c := by
    refine (hoPullbackRows.map_congr _ _ _ _ (W.map_id _) rfl ?_).trans hoPullbackRows.map_id
    refine NatTrans.ext (funext fun p => NatTrans.ext (funext fun q => ?_))
    exact congrArg (fun t => t.app (((W _⦋0⦌).obj p).obj q)) (vertexPower.map_id (op ⦋c.len⦌))
  map_comp f g := by
    refine (hoPullbackRows.map_congr _ _ _ _ (W.map_comp f.index.op g.index.op)
      (Category.comp_id (𝟙 terminalRows)).symm ?_).trans (hoPullbackRows.map_map _ _ _ _).symm
    refine NatTrans.ext (funext fun p => NatTrans.ext (funext fun q => ?_))
    exact congrArg (fun t => t.app (((W _⦋0⦌).obj p).obj q))
      (vertexPower.map_comp f.index.op g.index.op)

/-- The fibres over sequences are Segal in both directions. -/
theorem isSegalFamily_chainFibre (hW : IsTripleSegal W) : IsSegalFamily (chainFibre W) where
  row c p :=
    isSegalSpace_hoPullbackFunctor ((objectLeg W (op ⦋c.len⦌)).app p)
      ((pointRows (chainPoint c)).app p) (hW.row _ p)
      (isSegalSpace_comp_vertexPower_obj (hW.row _ p) (op ⦋c.len⦌))
        (@isSegalSpace_const _ kanComplex_stdSimplex_zero)
  column c q :=
    isSegalSpace_hoPullbackFunctor
      (Functor.whiskerRight (objectLeg W (op ⦋c.len⦌)) ((evaluation _ _).obj q))
      (Functor.whiskerRight (pointRows (chainPoint c)) ((evaluation _ _).obj q)) (hW.column _ q)
      (isSegalSpace_comp_vertexPower_obj (hW.column (op ⦋0⦌) q) (op ⦋c.len⦌))
      (@isSegalSpace_const _ kanComplex_stdSimplex_zero)

/-- The fibre over one object is levelwise contractible. -/
theorem isWeakEquivalence_toUnit_chainFibre (hW : IsTripleSegal W) (c : ChainShape (Objects W))
    (hc : c.len = 0) (p q : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (toUnit ((((chainFibre W).obj c).obj p).obj q)) := by
  obtain ⟨m, mark⟩ := c
  obtain rfl : m = 0 := hc
  have : SSet.KanComplex (((W _⦋0⦌).obj p).obj q) := (hW.row (op ⦋0⦌) p).kanComplex_obj q
  have := kanComplex_vertexPower (op ⦋0⦌) (((W _⦋0⦌).obj p).obj q)
  have : SSet.KanComplex (Δ[0] : SSet.{w}) := kanComplex_stdSimplex_zero
  have : IsIso (((objectLeg W (op ⦋0⦌)).app p).app q) := by
    refine ⟨vertexPower.π (op ⦋0⦌) _ (0 : Fin 1), ?_, vertexPower.hom_ext fun v => ?_⟩
    · change ((W.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app p).app q = 𝟙 _
      rw [SimplexCategory.const_eq_id, op_id, W.map_id]
      rfl
    · obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      change vertexPower.π _ _ _ ≫
        ((W.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app p).app q = _
      rw [SimplexCategory.const_eq_id, op_id, W.map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h := isWeakEquivalence_hoPullback_snd_of_isIso (((objectLeg W (op ⦋0⦌)).app p).app q)
    (((pointRows (chainPoint (⟨0, mark⟩ : ChainShape (Objects W)))).app p).app q)
  have hu : IsIso (toUnit (Δ[0] : SSet.{w})) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      toUnit_unique _ _⟩
  have key := h.comp (isWeakEquivalence_of_isIso (toUnit (Δ[0] : SSet.{w})))
  exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mp key

/-- The two parts of a sequence cut at an object are together its fibre, levelwise. -/
theorem isWeakEquivalence_lift_cut (hW : IsTripleSegal W) {m n : ℕ}
    (mark : Fin (m + n + 1) → Objects W) (p q : SimplexCategoryᵒᵖ) :
    let c : ChainShape (Objects W) := ⟨m + n, mark⟩
    IsWeakEquivalence (lift
      ((((chainFibre W).map
        (c.toRestrict (SimplexCategory.subinterval (n := m + n) 0 m (by omega)))).app p).app q)
      ((((chainFibre W).map
        (c.toRestrict (SimplexCategory.subinterval (n := m + n) m n le_rfl))).app p).app q)) := by
  intro c
  let Z : SimplicialObject SSet.{w} := W ⋙ (evaluation _ _).obj p ⋙ (evaluation _ _).obj q
  have hZ : IsSegalSpace Z := hW.depth p q
  let A := ((W _⦋0⦌).obj p).obj q
  have : SSet.KanComplex A := (hW.row (op ⦋0⦌) p).kanComplex_obj q
  have hP : IsSegalSpace (vertexPower.flip.obj A) := isSegalSpace_vertexPower_flip_obj A
  let cL := c.restrict (SimplexCategory.subinterval (n := m + n) 0 m (by omega))
  let cR := c.restrict (SimplexCategory.subinterval (n := m + n) m n le_rfl)
  let cM := cL.restrict (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))
  let fL : c ⟶ cL := c.toRestrict _
  let fR : c ⟶ cR := c.toRestrict _
  let gL : cL ⟶ cM := cL.toRestrict _
  let gR : cR ⟶ cM := ⟨SimplexCategory.const ⦋0⦌ ⦋n⦌ 0, fun v => congrArg mark (Fin.ext (by
    change (0 : ℕ) + m = m + 0
    omega))⟩
  have hfg : fL ≫ gL = fR ≫ gR := ChainShape.hom_ext
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => Fin.ext (by
      change m + 0 = 0 + m
      omega))))
  have := fun k => hZ.1 k
  have := fun k => hP.1 k
  have : SSet.KanComplex (Δ[0] : SSet.{w}) := kanComplex_stdSimplex_zero
  have hp : IsWeakEquivalence (hoPullback.lift
      (show 𝟙 (Δ[0] : SSet.{w}) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ from rfl)) :=
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_fst_of_isIso _ _)
      (by rw [hoPullback.lift_fst]; exact isWeakEquivalence_id _)
  have w : (((chainFibre W).map fL).app p).app q ≫ (((chainFibre W).map gL).app p).app q =
      (((chainFibre W).map fR).app p).app q ≫ (((chainFibre W).map gR).app p).app q := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, hfg,
      (chainFibre W).map_comp, NatTrans.comp_app, NatTrans.comp_app]
  have hX : ∀ {d e : ChainShape (Objects W)} (f : d ⟶ e),
      ((objectLeg W (op ⦋d.len⦌)).app p).app q ≫ (vertexPower.flip.obj A).map f.index.op =
        Z.map f.index.op ≫ ((objectLeg W (op ⦋e.len⦌)).app p).app q :=
    fun {d e} f => congrArg
      (fun t : W.obj (op ⦋d.len⦌) ⟶ objectPower W (op ⦋e.len⦌) => (t.app p).app q)
      (objectLeg_naturality f.index.op)
  have hY : ∀ {d e : ChainShape (Objects W)} (f : d ⟶ e),
      ((pointRows (chainPoint d)).app p).app q ≫ (vertexPower.flip.obj A).map f.index.op =
        𝟙 (Δ[0] : SSet.{w}) ≫ ((pointRows (chainPoint e)).app p).app q :=
    fun {d e} f => congrArg
      (fun t : terminalRows ⟶ objectPower W (op ⦋e.len⦌) => (t.app p).app q)
      (pointRows_chainPoint f)
  have hK₁ : ∀ k, SSet.KanComplex (((W.obj (op ⦋k⦌)).obj p).obj q) := hZ.1
  have hK₂ : ∀ k, SSet.KanComplex (((objectPower W (op ⦋k⦌)).obj p).obj q) := hP.1
  have hK₃ : SSet.KanComplex ((terminalRows.{w}.obj p).obj q) := kanComplex_stdSimplex_zero
  have key : IsWeakEquivalence (hoPullback.lift w) :=
    isWeakEquivalence_lift_hoPullback_map (hX fL) (hY fL) (hX fR) (hY fR) (hX gL) (hY gL) (hX gR)
      (hY gR) (hZ.2 m n).isWeakEquivalence_lift hp (hP.2 m n).isWeakEquivalence_lift w
  have hM := isWeakEquivalence_toUnit_chainFibre hW cM rfl p q
  have hK : ∀ d, SSet.KanComplex ((((chainFibre W).obj d).obj p).obj q) :=
    fun d => ((isSegalFamily_chainFibre hW).row d p).kanComplex_obj q
  have := hK cL
  have := hK cR
  have := hK cM
  have h := key.comp (isWeakEquivalence_lift_hoPullback_fst_snd hM
    ((((chainFibre W).map gL).app p).app q) ((((chainFibre W).map gR).app p).app q))
  rwa [show hoPullback.lift w ≫ lift (hoPullback.fst _ _) (hoPullback.snd _ _) =
      lift ((((chainFibre W).map fL).app p).app q) ((((chainFibre W).map fR).app p).app q) from
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, lift_fst, hoPullback.lift_fst])
      (by rw [Category.assoc, lift_snd, lift_snd, hoPullback.lift_snd])] at h

end CobordismGeneral.Exchange
