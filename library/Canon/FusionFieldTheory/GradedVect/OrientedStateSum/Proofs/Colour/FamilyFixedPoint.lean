/-
Families of homotopy fixed points of the rotations of the plane over a reduced simplicial set.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Circle
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Shift
import Canon.Lemmas.FusionFieldTheory.RotationSphere.DetectsTurn
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Families of fixed points

Let a simplicial group act on `E` along the fibres of a fibration `p : E ⟶ B`. The families over
`K` with given values in `B` form a Kan complex with an action, whose fixed points are families of
fixed points. When `K` has one vertex and `p` lifts against the boundaries of dimension at least
three, a family is fixed by the rotations of the plane as soon as the loop of one turn bounds in
the fibre at its one member.

## Main definitions and results

* `FusionFieldTheory.Colour.familySections`, `familySectionsModObj`: the families and the action.
* `FusionFieldTheory.Colour.exists_familySections_extension`: extension of families.
* `FusionFieldTheory.Colour.fixedFamilies`: fixed points of families as families of fixed points.
* `FusionFieldTheory.Colour.exists_map_fixedPoints_of_isNullTurn`: **families of fixed points.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open FusionFieldTheory.RotationSphere (IsNullTurn isNullTurn_iff)

noncomputable section

namespace FusionFieldTheory.Colour

universe u

section Sections

variable {G K E B : SSet.{u}} [GrpObj G] [ModObj G E] (p : E ⟶ B) (φ : K ⟶ B)

/-- The families of points of `E` over `K` with values `φ` in `B`. -/
def familySections : ((ihom K).obj E).Subcomplex where
  obj n := {a | ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (x : K.obj c),
    p.app c (a.app c b x) = φ.app c x}
  map θ _ ha c b x := ha c (θ ≫ b) x

variable {p} (hp : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (z : E.obj c),
  p.app c (smulApp G E g z) = p.app c z)

/-- The action on the members of a family. -/
@[reducible] def familySectionsModObj : ModObj G (familySections p φ : SSet.{u}) where
  smul :=
    { app := fun n => ↾fun x => ⟨
        { app := fun c b => ↾fun t => smulApp G E (G.map b x.1) (x.2.1.app c b t)
          naturality := fun {c d} θ b => by
            ext t
            refine Eq.trans ?_ (map_smulApp G E θ (G.map b x.1) (x.2.1.app c b t)).symm
            exact congrArg₂ (smulApp G E) (Functor.map_comp_apply G b θ x.1)
              (ihom_app_map x.2.1 b θ t) },
        fun c b t => (hp c _ _).trans (x.2.2 c b t)⟩
      naturality := fun n m θ => by
        ext x
        refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
        ext t
        exact congrArg (fun g => smulApp G E g (x.2.1.app c (θ ≫ b) t))
          (Functor.map_comp_apply G θ b x.1).symm }
  one_smul := by
    refine NatTrans.ext (funext fun n => ?_)
    ext x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext t
    exact (congrArg (fun g => smulApp G E g (x.2.1.app c b t)) (map_oneApp G b)).trans
      (oneApp_smulApp G E _)
  mul_smul := by
    refine NatTrans.ext (funext fun n => ?_)
    ext x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext t
    have h : G.map b (mulApp G x.1.1 x.1.2) = mulApp G (G.map b x.1.1) (G.map b x.1.2) :=
      (congrArg (fun f => f (x.1.1, x.1.2)) ((MonObj.mul (X := G)).naturality b)).symm
    exact (congrArg (fun g => smulApp G E g (x.2.1.app c b t)) h).trans (mulApp_smulApp G E _ _ _)

/-- A fixed point among the families gives a fixed point at every point of the exponent. -/
def fixedFamilies :
    letI := familySectionsModObj φ hp
    K ⊗ homotopyFixedPoints G (familySections p φ : SSet.{u}) ⟶ homotopyFixedPoints G E :=
  letI := familySectionsModObj φ hp
  { app := fun n => ↾fun z => ⟨
      { app := fun c b => ↾fun e => (z.2.1.app c b e).1.app c (𝟙 c) (K.map b z.1)
        naturality := fun {c d} θ b => by
          ext e
          refine Eq.trans ?_ (ihom_app_map_id (z.2.1.app c b e).1 θ (K.map b z.1))
          refine (congrArg₂
            (fun (a : (familySections p φ : SSet.{u}).obj d) x => a.1.app d (𝟙 d) x)
            (ihom_app_map z.2.1 b θ e) (Functor.map_comp_apply K b θ z.1)).trans ?_
          exact congrArg (fun b' => (z.2.1.app c b e).1.app d b' _) (Category.comp_id θ) },
      fun c b g e => by
        refine (congrArg (fun a : (familySections p φ : SSet.{u}).obj c =>
          a.1.app c (𝟙 c) (K.map b z.1)) (z.2.2 c b g e)).trans ?_
        exact congrArg (fun g' => smulApp G E g' _) (Functor.map_id_apply G c g)⟩
    naturality := fun n m θ => by
      ext z
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext e
      exact congrArg _ (Functor.map_comp_apply K θ b z.1).symm }

/-- The fixed points of families lie over the values of the families. -/
theorem fixedFamilies_value (n : SimplexCategoryᵒᵖ) (x : K.obj n)
    (a : letI := familySectionsModObj φ hp
      (homotopyFixedPoints G (familySections p φ : SSet.{u})).obj n)
    (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (e : (homotopyFixedPoints.universalSpace G).obj c) :
    p.app c (((fixedFamilies φ hp).app n (x, a)).1.app c b e) = φ.app c (K.map b x) :=
  (a.1.app c b e).2 c (𝟙 c) _

omit hp in
/-- **Extension of families.** A family on `T` and values on `S` which agree extend to a family on
`Y` when the union product lifts against `p`. -/
theorem exists_familySections_extension {Y : SSet.{u}} (S : K.Subcomplex) (T : Y.Subcomplex)
    (h : HasLiftingProperty (S.unionProd T).ι p)
    (F : (T : SSet.{u}) ⟶ (familySections p φ : SSet.{u})) (τ : (S : SSet.{u}) ⊗ Y ⟶ E)
    (hτp : τ ≫ p = fst _ _ ≫ S.ι ≫ φ)
    (hτ : ∀ (c : SimplexCategoryᵒᵖ) (x : (S : SSet.{u}).obj c) (z : (T : SSet.{u}).obj c),
      τ.app c (x, z.1) = (F.app c z).1.app c (𝟙 c) x.1) :
    ∃ g : Y ⟶ (familySections p φ : SSet.{u}), T.ι ≫ g = F ∧
      ∀ (c c' : SimplexCategoryᵒᵖ) (b : c ⟶ c') (x : (S : SSet.{u}).obj c') (z : Y.obj c),
        (g.app c z).1.app c' b x.1 = τ.app c' (x, Y.map b z) := by
  classical
  have mem : ∀ {c} (z : (S.unionProd T).obj c), z.1.2 ∉ T.obj c → z.1.1 ∈ S.obj c := fun z hz =>
    ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 z.2).elim
      (fun h₂ => absurd h₂ hz) (fun h₁ => h₁)
  have hF : ∀ {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (z : (T : SSet.{u}).obj c) (x : K.obj c),
      (F.app d ((T : SSet.{u}).map θ z)).1.app d (𝟙 d) (K.map θ x) =
        E.map θ ((F.app c z).1.app c (𝟙 c) x) := fun {c d} θ z x => by
    have e : (F.app d ((T : SSet.{u}).map θ z)).1 =
        ((ihom K).obj E).map θ (F.app c z).1 :=
      congrArg Subtype.val (NatTrans.naturality_apply F θ z)
    rw [e]
    exact (congrArg (fun b => (F.app c z).1.app d b (K.map θ x)) (Category.comp_id θ)).trans
      (ihom_app_map_id (F.app c z).1 θ x)
  let top : (S.unionProd T : SSet.{u}) ⟶ E :=
    { app := fun c => ↾fun z => if hz : z.1.2 ∈ T.obj c then
          (F.app c ⟨z.1.2, hz⟩).1.app c (𝟙 c) z.1.1
        else τ.app c (⟨z.1.1, mem z hz⟩, z.1.2)
      naturality := fun c d θ => by
        ext z
        change (if hz : Y.map θ z.1.2 ∈ T.obj d then _ else _) = E.map θ (if hz : _ then _ else _)
        by_cases hz : z.1.2 ∈ T.obj c
        · have hz' : Y.map θ z.1.2 ∈ T.obj d := T.map θ hz
          refine (dif_pos hz').trans (Eq.trans ?_ (congrArg (E.map θ) (dif_pos hz).symm))
          exact hF θ ⟨_, hz⟩ z.1.1
        · refine Eq.trans ?_ (congrArg (E.map θ) (dif_neg hz).symm)
          refine Eq.trans ?_ (NatTrans.naturality_apply τ θ _)
          split_ifs with hz'
          · exact (hτ d ⟨K.map θ z.1.1, S.map θ (mem z hz)⟩ ⟨_, hz'⟩).symm
          · rfl }
  have sq : CommSq top (S.unionProd T).ι p (fst _ _ ≫ φ) := ⟨by
    ext c z
    change p.app c (if hz : z.1.2 ∈ T.obj c then _ else _) = φ.app c z.1.1
    split_ifs with hz
    · exact (F.app c ⟨_, hz⟩).2 c (𝟙 c) z.1.1
    · exact congrArg (fun t => t.app c (⟨z.1.1, mem z hz⟩, z.1.2)) hτp⟩
  let l := sq.lift
  let g : Y ⟶ (familySections p φ : SSet.{u}) :=
    { app := fun c => ↾fun d => ⟨
        { app := fun c' b => ↾fun (x : K.obj c') =>
            l.app c' (show (K ⊗ Y).obj c' from (x, Y.map b d))
          naturality := fun {c' c''} θ b => by
            ext x
            refine Eq.trans ?_
              (NatTrans.naturality_apply l θ (show (K ⊗ Y).obj c' from (x, Y.map b d)))
            exact congrArg (fun y => l.app c'' ((K.map θ x, y) : (K ⊗ Y).obj c''))
              (Functor.map_comp_apply Y b θ d) },
        fun c' b x =>
          congrArg (fun t => t.app c' (show (K ⊗ Y).obj c' from (x, Y.map b d))) sq.fac_right⟩
      naturality := fun c c' θ => by
        ext d
        refine Subtype.ext (Functor.HomObj.ext (funext fun c'' => funext fun b => ?_))
        ext x
        exact congrArg (fun y => l.app c'' ((x, y) : (K ⊗ Y).obj c''))
          (Functor.map_comp_apply Y θ b d).symm }
  refine ⟨g, ?_, fun c c' b x z => ?_⟩
  swap
  · have hz : (x.1, Y.map b z) ∈ (S.unionProd T).obj c' :=
      (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)
    refine Eq.trans (congrArg (fun t => t.app c' ⟨_, hz⟩) sq.fac_left) ?_
    change (if hz : _ then _ else _) = _
    split_ifs with h'
    · exact (hτ c' x ⟨_, h'⟩).symm
    · rfl
  ext c z
  refine Subtype.ext (Functor.HomObj.ext (funext fun c' => funext fun b => ?_))
  ext x
  have hz : (x, Y.map b z.1) ∈ (S.unionProd T).obj c' :=
    (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (T.map b z.2))
  refine Eq.trans (congrArg (fun t => t.app c' ⟨_, hz⟩) sq.fac_left) ?_
  change (if hz : _ then _ else _) = _
  refine (dif_pos (show Y.map b z.1 ∈ T.obj c' from T.map b z.2)).trans ?_
  have e : (F.app c' ((T : SSet.{u}).map b z)).1 = ((ihom K).obj E).map b (F.app c z).1 :=
    congrArg Subtype.val (NatTrans.naturality_apply F b z)
  exact (congrArg (fun a : ((ihom K).obj E).obj c' => a.app c' (𝟙 c') x) e).trans
    (congrArg (fun b' => (F.app c z).1.app c' b' x) (Category.comp_id b))

omit hp in
/-- The families along a Kan fibration form a Kan complex. -/
theorem kanComplex_familySections [Fibration p] :
    SSet.KanComplex (familySections p φ : SSet.{u}) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {F b} sq => ?_⟩
  have h := (SSet.anodyneExtensions_unionProd_ι (⊥ : K.Subcomplex) Λ[n + 1, i]
    (SSet.anodyneExtensions.horn_ι i)) p ((fibration_iff _).1 inferInstance)
  have e : ∀ c, ((⊥ : K.Subcomplex) : SSet.{u}).obj c → False := fun c x => x.2
  let τ : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[n + 1] ⟶ E :=
    { app := fun c => ↾fun x => (e c x.1).elim
      naturality := fun c d θ => by ext x; exact (e c x.1).elim }
  obtain ⟨g, hg, -⟩ := exists_familySections_extension φ ⊥ Λ[n + 1, i] h F τ
    (by ext c x; exact (e c x.1).elim) fun c x _ => (e c x).elim
  exact ⟨⟨{ l := g, fac_left := hg
            fac_right := Limits.IsTerminal.hom_ext Limits.terminalIsTerminal _ _ }⟩⟩

end Sections

section Turn

variable {K E B : SSet.{0}}

/-- **Families of fixed points.** Over a simplicial set with one vertex, a family of points is
the family underlying one of fixed points of the rotations of the plane, with the same values in
the base, if the fibration lifts against the boundaries of dimension at least three and the loop
of one turn bounds in the fibre at the one member. -/
theorem exists_map_fixedPoints_of_isNullTurn
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)) E]
    (p : E ⟶ B) [Fibration p]
    (hp : ∀ (c : SimplexCategoryᵒᵖ)
      (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)).obj c)
      (z : E.obj c),
      p.app c (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
        E g z) = p.app c z)
    (hfill : LiftsFrom p 3) (s : K _⦋0⦌) (hK : ∀ x : K _⦋0⦌, x = s) (w : K ⟶ E)
    (hθ : ∃ τ : Δ[2] ⟶ E, ∂Δ[2].ι ≫ τ = turnBoundary 1 ≫
        orbitAt (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))
          (w.app (op ⦋0⦌) s) ∧
      τ ≫ p = SSet.const (p.app (op ⦋0⦌) (w.app (op ⦋0⦌) s))) :
    ∃ H : K ⟶ homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)) E,
      H ≫ homotopyFixedPoints.forget _ E = w ∧
      ∀ (n : SimplexCategoryᵒᵖ) (a : K.obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
        (e : (homotopyFixedPoints.universalSpace
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2))).obj c),
        p.app c ((H.app n a).1.app c b e) = p.app c (w.app c (K.map b a)) := by
  let R := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 2)
  let φ := w ≫ p
  let _ := familySectionsModObj (G := R) φ hp
  have := kanComplex_familySections (p := p) φ
  let W : (familySections p φ : SSet.{0}) _⦋0⦌ :=
    ⟨Functor.HomObj.ofNatTrans w, fun _ _ _ => rfl⟩
  let S : K.Subcomplex := SSet.Subcomplex.range (SSet.const s : Δ[0] ⟶ K)
  have hS : ∀ {c : SimplexCategoryᵒᵖ} (x : (S : SSet.{0}).obj c),
      x.1 = K.map (c.unop.const ⦋0⦌ 0).op s := fun x => by
    obtain ⟨y, hy⟩ := x.2
    exact hy.symm
  have hL : ∀ (n : ℕ) (x : K.nonDegenerate n), x.1 ∉ S.obj _ → 1 ≤ n := fun n x hx => by
    rcases n with _ | n
    · refine absurd ⟨SSet.stdSimplex.obj₀Equiv.symm 0, ?_⟩ hx
      exact (const_app_vertex _ _).trans (hK _).symm
    · omega
  -- boundaries of families are filled as soon as they are filled at the vertex
  have key : ∀ m, 2 ≤ m → ∀ (F : (∂Δ[m] : SSet.{0}) ⟶ (familySections p φ : SSet.{0}))
      (τ : Δ[m] ⟶ E), τ ≫ p = SSet.const (φ.app (op ⦋0⦌) s) →
      (∀ (c : SimplexCategoryᵒᵖ) (z : (∂Δ[m] : SSet.{0}).obj c),
        τ.app c z.1 = (F.app c z).1.app c (𝟙 c) (K.map (c.unop.const ⦋0⦌ 0).op s)) →
      ∃ g : Δ[m] ⟶ (familySections p φ : SSet.{0}), ∂Δ[m].ι ≫ g = F := fun m hm F τ hτp hτ => by
    refine (exists_familySections_extension φ S ∂Δ[m]
      ((hasLiftingProperty_unionProd_iff _ _ p).2 (hfill.restrictFib S 1 hL m (by omega))) F
      (snd _ _ ≫ τ) ?_ fun c x z => (hτ c z).trans (congrArg _ (hS x).symm)).imp
        fun _ hg => hg.1
    ext c x
    refine (congrArg (fun t => t.app c x.2) hτp).trans ?_
    exact (NatTrans.naturality_apply φ (c.unop.const ⦋0⦌ 0).op s).symm.trans
      (congrArg (φ.app c) (hS x.1).symm)
  -- the loop of one turn bounds among the families
  obtain ⟨τ, hτ, hτp⟩ := hθ
  have hnull : IsNullTurn (orbitAt R W) := by
    refine key 2 le_rfl _ τ hτp fun c z => ?_
    refine (congrArg (fun t => t.app c z) hτ).trans ?_
    refine congrArg₂ (smulApp R E) (Functor.map_id_apply R c _).symm ?_
    exact (NatTrans.naturality_apply w _ s).symm
  -- boundaries of dimension at least three bound at the vertex
  have hY : ∀ n, 3 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶ (familySections p φ : SSet.{0}),
      (∀ v : (∂Δ[n] : SSet.{0}) _⦋0⦌, SSet.π₀.mk (F.app _ v) = SSet.π₀.mk W) →
      ∃ g : Δ[n] ⟶ (familySections p φ : SSet.{0}), ∂Δ[n].ι ≫ g = F := fun n hn F _ => by
    let f : (∂Δ[n] : SSet.{0}) ⟶ E :=
      { app := fun c => ↾fun z => (F.app c z).1.app c (𝟙 c) (K.map (c.unop.const ⦋0⦌ 0).op s)
        naturality := fun c d θ => by
          ext z
          have e : (F.app d ((∂Δ[n] : SSet.{0}).map θ z)).1 =
              ((ihom K).obj E).map θ (F.app c z).1 :=
            congrArg Subtype.val (NatTrans.naturality_apply F θ z)
          refine (congrArg (fun a : ((ihom K).obj E).obj d => a.app d (𝟙 d) _) e).trans ?_
          refine (congrArg₂ (fun b x => (F.app c z).1.app d b x) (Category.comp_id θ) ?_).trans
            (ihom_app_map_id (F.app c z).1 θ _)
          exact Functor.map_comp_apply K (c.unop.const ⦋0⦌ 0).op θ s }
    have sq : CommSq f ∂Δ[n].ι p (SSet.const (φ.app (op ⦋0⦌) s)) := ⟨by
      ext c z
      exact ((F.app c z).2 c (𝟙 c) _).trans (NatTrans.naturality_apply φ _ s)⟩
    have := hfill n hn
    exact key n (by omega) F sq.lift sq.fac_right fun c z =>
      congrArg (fun t => t.app c z) sq.fac_left
  have hW : (orbitAt R W).app (op ⦋0⦌) (oneApp R (op ⦋0⦌)) = W :=
    (orbitAt_app_zero W _).trans (oneApp_smulApp R _ W)
  obtain ⟨t, h₀, h₁, h₂⟩ := (isNullTurn_iff _).1 hnull
  obtain ⟨h, hh⟩ := exists_fixedPoint_of_orbit_null_component W
    (exists_edge_from_one_rotationGroup 2)
    (exists_orbit_filler_of_rotationLoop W ⟨t, h₀.trans (congrArg _ hW),
      h₁.trans (congrArg (fun b => smulApp R (familySections p φ : SSet.{0}) rotationLoop
          ((familySections p φ : SSet.{0}).map b W))
        (congrArg Quiver.Hom.op (Subsingleton.elim _ _))),
      h₂.trans (congrArg _ hW)⟩) hY
  -- the family of the fixed point
  let H : K ⟶ homotopyFixedPoints R E := lift (𝟙 K) (SSet.const h) ≫ fixedFamilies φ hp
  refine ⟨H, ?_, fun n a c b e => fixedFamilies_value φ hp n a _ c b e⟩
  ext n a
  refine (homotopyFixedPoints.forget_app_apply R E n (H.app n a)).trans ?_
  have e₁ : h.1.app n (n.unop.const ⦋0⦌ 0).op (fun _ => oneApp R n) =
      (familySections p φ : SSet.{0}).map (n.unop.const ⦋0⦌ 0).op W := by
    rw [← hh, homotopyFixedPoints.forget_app_apply]
    refine Eq.trans ?_ (ihom_app_map h.1 (𝟙 _) (n.unop.const ⦋0⦌ 0).op _)
    refine congrArg₂ (fun b y => h.1.app n b y) (Category.id_comp _).symm (funext fun i => ?_)
    exact (map_oneApp R _).symm
  refine (congrArg₂ (fun (a' : (familySections p φ : SSet.{0}).obj n) x => a'.1.app n (𝟙 n) x) e₁
    (Functor.map_id_apply K n a)).trans ?_
  rfl

end Turn

end FusionFieldTheory.Colour
